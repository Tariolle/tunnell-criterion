"""Merge two closed Lean 4.34.1 lean4export streams, preserving the first."""
from array import array
import argparse
from collections import Counter
from contextlib import closing
from pathlib import Path
import sqlite3
import struct
import tempfile
import time

from orjson import dumps, loads, OPT_SORT_KEYS
import zstandard as zstd

from scan_solution import (Names, atomic_file, header, lines, low_priority, members,
                           peak_mib)

# Hash-cons the smaller DAG on disk. A key contains the constructor, scalar
# fields and child IDs in OURS. A solution node can match only if every
# child matched. Equality compares complete keys, with no digest collisions.
MISS = -1
APP = struct.Struct('<II')
PREFIX = ('TunnellPort', 'Renamed')


def key(row):
    if 'app' in row:
        v = row['app']
        return b'A' + APP.pack(v['fn'], v['arg'])
    return dumps(row, option=OPT_SORT_KEYS)


def ref(table, i):
    if type(i) is not int or i < 0:
        raise ValueError(f'Invalid reference {i!r}')
    return table[i]  # IndexError on a forward or missing reference


class Maps:
    def __init__(self):
        self.n = array('i', [0])
        self.l = array('i', [0])
        self.e = array('i')
        self.renamed = {}
        self.used = set()

    def constant(self, i):
        if i <= 0:
            raise ValueError(f'Invalid constant name ID {i!r}')
        self.used.add(i)
        return self.renamed.get(i, ref(self.n, i))

    def level(self, row):
        if 'succ' in row:
            row['succ'] = ref(self.l, row['succ'])
        elif 'param' in row:
            row['param'] = ref(self.n, row['param'])
        else:
            (op, pair), = row.items()
            if op not in ('max', 'imax') or len(pair) != 2:
                raise ValueError(row)
            row[op] = [ref(self.l, i) for i in pair]

    def expr(self, row):
        (op, v), = row.items()
        if op == 'app':
            v['fn'] = ref(self.e, v['fn'])
            v['arg'] = ref(self.e, v['arg'])
        elif op == 'const':
            v['name'] = self.constant(v['name'])
            v['us'] = [ref(self.l, i) for i in v['us']]
        elif op == 'sort':
            row[op] = ref(self.l, v)
        elif op in ('lam', 'forallE', 'letE'):
            v['name'] = ref(self.n, v['name'])
            v['type'] = ref(self.e, v['type'])
            v['body'] = ref(self.e, v['body'])
            if op == 'letE':
                v['value'] = ref(self.e, v['value'])
        elif op == 'proj':
            v['typeName'] = self.constant(v['typeName'])
            v['struct'] = ref(self.e, v['struct'])
        elif op == 'mdata':
            v['expr'] = ref(self.e, v['expr'])
        elif op not in ('bvar', 'strVal', 'natVal'):
            raise ValueError(f'Unknown expression {op}')

    def declaration(self, kind, v):
        v['name'] = self.constant(v['name'])
        v['levelParams'] = [ref(self.n, i) for i in v['levelParams']]
        v['type'] = ref(self.e, v['type'])
        if kind in ('def', 'thm', 'opaque'):
            v['value'] = ref(self.e, v['value'])
        if 'all' in v:
            v['all'] = [self.constant(i) for i in v['all']]
        if kind == 'inductive':
            v['ctors'] = [self.constant(i) for i in v['ctors']]
        elif kind == 'ctor':
            v['induct'] = self.constant(v['induct'])
        elif kind == 'rec':
            for rule in v['rules']:
                rule['ctor'] = self.constant(rule['ctor'])
                rule['rhs'] = ref(self.e, rule['rhs'])


def check_id(i, table):
    if type(i) is not int or i != len(table):
        raise ValueError(f'Expected ID {len(table)}, got {i}')


class Dag:
    def __init__(self):
        self.names = Names()
        self.ids = Maps()
        self.decls = {}
        self.roots = set()

    def primitive(self, row):
        """Remove the row ID and translate references to the common ID space."""
        ids = self.ids
        if 'ie' in row:
            i = row.pop('ie')
            ids.expr(row)
            table = ids.e
        elif 'in' in row:
            self.names.add(row)
            i = row.pop('in')
            (op, v), = row.items()
            if v['pre'] == 0 and op == 'str':
                self.roots.add(v['str'])
            v['pre'] = ref(ids.n, v['pre'])
            table = ids.n
        elif 'il' in row:
            i = row.pop('il')
            ids.level(row)
            table = ids.l
        else:
            return None
        check_id(i, table)
        return table

    def declare(self, kind, v):
        i = v['name']
        name = self.names.resolve(i)
        if name in self.decls:
            raise ValueError(f'Duplicate declaration {name}')
        self.decls[name] = i
        self.ids.declaration(kind, v)
        return name

    def check_refs(self, external=()):
        missing = self.ids.used.difference(self.decls.values())
        for i in missing:
            name = self.names.resolve(i)
            if name not in external:
                raise ValueError(f'Unresolved constant {name}')

    def maxima(self):
        return {'in': len(self.ids.n)-1, 'il': len(self.ids.l)-1, 'ie': len(self.ids.e)-1}


def build_probes(path, db, shared):
    rows = lines(path)
    meta = header(rows)
    dag = Dag()
    compare = {}
    groups = []
    db.executescript('''
        PRAGMA journal_mode=OFF;
        PRAGMA synchronous=OFF;
        PRAGMA cache_size=-196608;
        PRAGMA locking_mode=EXCLUSIVE;
        CREATE TABLE probes(k BLOB PRIMARY KEY, id INTEGER) WITHOUT ROWID;
    ''')
    insert = db.cursor()
    for no, raw in enumerate(rows, 2):
        try:
            row = loads(raw)
            table = dag.primitive(row)
            if table is not None:
                insert.execute('INSERT INTO probes VALUES (?,?)', (key(row), len(table)))
                table.append(len(table))
            else:
                group = []
                for kind, body in members(row):
                    name = dag.declare(kind, body)
                    if name in shared:
                        compare[name] = (kind, body)
                    group.append(name)
                if 'inductive' in row:
                    groups.append(group)
        except Exception as exc:
            raise ValueError(f'{path}:{no}: {exc}') from exc
    db.commit()
    # Hold a single read transaction. Per-row Windows file locks otherwise
    # dominate the lookup time for millions of SELECTs.
    db.execute('BEGIN')
    # These arrays now run in the opposite direction: OURS -> SOLUTION.
    for table, start in ((dag.ids.e, 0), (dag.ids.n, 1), (dag.ids.l, 1)):
        table[start:] = array('i', [MISS]) * (len(table) - start)
    return meta, dag, compare, groups

def matched(cursor, k, table, back):
    item = cursor.execute('SELECT id FROM probes WHERE k=?', (k,)).fetchone()
    if not item:
        return MISS
    i, = item
    back[i] = len(table)
    return i


def compare_decl(name, kind, v, original, report, counts):
    ours_kind, ours = original
    differences = [field for field in sorted(ours.keys() | v.keys())
                   if ours.get(field) != v.get(field)]
    if kind != ours_kind:
        differences.append('kind')
    counts['different' if differences else 'identical'] += 1
    report.write(dumps(dict(action='drop', name=name, kind=kind, ours_kind=ours_kind,
                            identical=not differences, differences=differences)) + b'\n')


def match_solution(path, db, meta, ours, compare, report, counts, out):
    rows = lines(path, tee=out)
    first = header(rows)
    if first['lean'] != meta['lean']:
        raise ValueError(f'Incompatible Lean builds: {first} / {meta}')
    dag = Dag()
    cursor = db.cursor()
    ids = dag.ids
    e = ids.e
    back = ours.ids.e
    for no, raw in enumerate(rows, 2):
        try:
            row = loads(raw)
            if 'app' in row and 'ie' in row:
                # The vast majority of solution rows are apps. Once either
                # child is missing, the parent cannot be in the smaller DAG.
                v = row['app']
                f, a = v['fn'], v['arg']
                if (type(f) is not int or type(a) is not int or f < 0 or a < 0
                        or row['ie'] != len(e) or len(row) != 2 or len(v) != 2):
                    raise ValueError(f'Bad app {row}')
                fn, arg = e[f], e[a]
                e.append(MISS if fn == MISS or arg == MISS else
                         matched(cursor, b'A' + APP.pack(fn, arg), e, back))
                continue
            table = dag.primitive(row)
            if table is None:
                for kind, body in members(row):
                    name = dag.declare(kind, body)
                    if name in compare:
                        compare_decl(name, kind, body, compare.pop(name), report, counts)
            else:
                if table is e:
                    reverse = back
                    v = row.get('lam') or row.get('forallE') or row.get('letE')
                    if ((v and (v['body'] == MISS or v['type'] == MISS)) or
                            ('const' in row and row['const']['name'] == MISS)):
                        e.append(MISS)
                        continue
                elif table is ids.n:
                    reverse = ours.ids.n
                else:
                    reverse = ours.ids.l
                table.append(matched(cursor, key(row), table, reverse))
        except Exception as exc:
            raise ValueError(f'{path}:{no}: {exc}') from exc
    dag.check_refs()
    ours.check_refs(dag.decls)
    return dag.maxima(), dag.decls, dag.roots


def plan(ours, solution, shared, groups, roots, report, counts):
    drop = set()
    rename = set()
    for name, i in ours.decls.items():
        if name in solution:
            if name in shared:
                drop.add(i)
            else:
                rename.add(i)
    for group in groups:
        modes = {(i in drop, i in rename) for i in map(ours.decls.get, group)}
        if len(modes) != 1:
            raise ValueError(f'Mixed drop/rename/keep in one inductive block: {group}')
    if rename and any(x in ours.decls and ours.decls[x] in rename
                      for x in ('Quot', 'Quot.mk', 'Quot.lift', 'Quot.ind')):
        raise ValueError('The built-in quotient package cannot be renamed. Share all four names.')
    prefix = list(PREFIX)
    if rename:
        # Keep the new root disjoint from ALL input names, including binders.
        for n in range(1, len(roots) + len(ours.roots) + 2):
            if prefix[0] not in roots and prefix[0] not in ours.roots:
                break
            prefix[0] = PREFIX[0] + str(n)
    # A pure challenge contributes no retained proofs. Its otherwise unused
    # sorryAx must not be added as a new axiom. Suppress its entire orphan DAG.
    sorry = ours.decls.get('sorryAx')
    challenge = (sorry is not None and 'sorryAx' in shared and 'sorryAx' not in solution
                 and len(drop) + 1 == len(ours.decls))
    if challenge:
        counts['unused_challenge_axiom'] = 1
        report.write(dumps(dict(action='omit-unused', name='sorryAx')) + b'\n')
    elif sorry is not None and sorry not in drop:
        raise ValueError('Refusing to add sorryAx with retained declarations')
    for name, i in ours.decls.items():
        if i in drop or challenge:
            continue
        if i in rename:
            counts['renamed'] += 1
            report.write(dumps(dict(action='rename', name=name,
                                    to='.'.join(prefix + [name]))) + b'\n')
        else:
            counts['added'] += 1
            report.write(dumps(dict(action='keep', name=name)) + b'\n')
    return drop, rename, prefix, challenge


def affected(row, maxima):
    """Can a previously identical expression now refer to a renamed constant?"""
    (op, v), = row.items()
    e = maxima['ie']
    if op == 'const':
        return v['name'] > maxima['in']
    if op == 'proj':
        return v['typeName'] > maxima['in'] or v['struct'] > e
    if op == 'app':
        return v['fn'] > e or v['arg'] > e
    if op in ('lam', 'forallE', 'letE'):
        return v['type'] > e or v['body'] > e or v.get('value', -1) > e
    return op == 'mdata' and v['expr'] > e


def emit_ours(path, out, maxima, ours, drop, rename, prefix, intern):
    next_id = {k: v+1 for k, v in maxima.items()}
    ids = ours.ids
    ids.used.clear()

    def emit(tag, row):
        i = next_id[tag]
        row[tag] = i
        next_id[tag] += 1
        out.write(dumps(row) + b'\n')
        return i

    # Clone just the paths of renamed constants. Do not rename binders,
    # universe parameters or other names sharing a namespace prefix.
    clones = {}
    if rename:
        for i in rename:
            while i and i not in clones:
                clones[i] = None
                i = ours.names.parents[i]
        pre = 0
        for part in prefix:
            pre = emit('in', {'str': {'pre': pre, 'str': part}})
        clones[0] = pre

    rows = lines(path)
    header(rows)
    for raw in rows:
        row = loads(raw)
        if 'in' in row:
            i = row.pop('in')
            (op, v), = row.items()
            parent = v['pre']
            v['pre'] = ids.n[parent]
            if not intern or ids.n[i] == MISS:
                ids.n[i] = emit('in', row)
            if i in clones:
                v['pre'] = clones[parent]
                clones[i] = emit('in', row)
                if i in rename:
                    ids.renamed[i] = clones[i]
        elif 'il' in row:
            i = row.pop('il')
            ids.level(row)
            if not intern or ids.l[i] == MISS:
                ids.l[i] = emit('il', row)
        elif 'ie' in row:
            i = row.pop('ie')
            ids.expr(row)
            if not intern or ids.e[i] == MISS or (rename and affected(row, maxima)):
                ids.e[i] = emit('ie', row)
        else:
            decls = list(members(row))
            if decls[0][1]['name'] in drop:
                continue
            for kind, v in decls:
                ids.declaration(kind, v)
            out.write(dumps(row) + b'\n')
    return {k: v-1 for k, v in next_id.items()}

def merge(solution, ours_path, shared_path, output, intern=False):
    start = time.monotonic()
    report_path = Path(str(output) + '.report.ndjson')
    output = Path(output)
    for path in (solution, ours_path, shared_path):
        if Path(path).resolve() in (output.resolve(), report_path.resolve()):
            raise ValueError(f'Would overwrite input {path}')
    def stamp(path):
        st = Path(path).stat()
        return st.st_size, st.st_mtime_ns
    original = stamp(ours_path)
    with open(shared_path, encoding='utf-8-sig') as f:
        shared = {line.rstrip('\r\n') for line in f}
    counts = Counter()
    with tempfile.TemporaryDirectory(dir=output.parent) as tmp, \
            closing(sqlite3.connect(str(Path(tmp)/'dag.db'))) as db, \
            atomic_file(output) as dest, atomic_file(report_path) as report:
        meta, ours, compare, groups = build_probes(ours_path, db, shared)
        print('OURS indexed', ours.maxima(), 'seconds=%.2f' % (time.monotonic()-start), flush=True)
        with zstd.ZstdCompressor(level=3, write_checksum=True).stream_writer(dest, closefd=False) as out:
            maxima, decls, roots = match_solution(solution, db, meta, ours, compare, report, counts, out)
            print('SOLUTION validated', maxima, 'seconds=%.2f' % (time.monotonic()-start), flush=True)
            drop, rename, prefix, challenge = plan(ours, decls, shared, groups, roots, report, counts)
            final = maxima if challenge else emit_ours(ours_path, out, maxima, ours,
                                                       drop, rename, prefix, intern)
            if original != stamp(ours_path):
                raise ValueError('OURS changed between passes')
        result = dict(counts=counts, max=final, solution_max=maxima, intern=intern,
                      declarations=len(decls)+counts['added']+counts['renamed'])
        report.write(dumps(result) + b'\n')
    print(result, 'seconds=%.2f peak_MiB=%.1f' % (time.monotonic()-start, peak_mib()))
    return result


if __name__ == '__main__':
    low_priority()
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('solution')
    p.add_argument('ours')
    p.add_argument('--shared', required=True, help='UTF-8 declaration names, one per line')
    p.add_argument('--out', required=True, help='write .ndjson.zst plus .report.ndjson')
    p.add_argument('--intern', action='store_true',
                   help='reuse equal primitives (required by nanoda)')
    args = p.parse_args()
    merge(args.solution, args.ours, args.shared, args.out, args.intern)
