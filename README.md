# A Lean Proof of Tunnell's Theorem and Its Converse for Congruent Numbers

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25519360.svg)](https://doi.org/10.5281/zenodo.25519360)

A positive integer is *congruent* if it is the area of a right triangle with rational sides. For a squarefree `n`, count the integer solutions `(x, y, z)` of two equations:

- if `n` is odd, `A n` from `n = 2x² + y² + 32z²` and `B n` from `n = 2x² + y² + 8z²`;
- if `n` is even, `C n` from `n = 8x² + 2y² + 64z²` and `D n` from `n = 8x² + 2y² + 16z²`.

**`n` is congruent exactly when the first equation has half as many solutions as the second.**

```lean
theorem Tunnell_odd_converse (n : ℕ) (hsqf : Squarefree n) (hodd : Odd n) :
    2 * (A n).ncard = (B n).ncard → congruentNumber n

theorem Tunnell_even_converse (n : ℕ) (hsqf : Squarefree n) (heven : Even n) :
    2 * (C n).ncard = (D n).ncard → congruentNumber n
```

Tunnell proved in 1983 that congruent numbers satisfy the criterion. The converse needed the weak Birch and Swinnerton-Dyer conjecture for the curves `y² = x³ − n²x`. The definitions and the four statements, `Tunnell_odd`, `Tunnell_even` and their converses, are those of [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/e688457d92e4b8e29c5b1d9929df72c01d00191a/FormalConjectures/Wikipedia/CongruentNumber.lean).

## How the proof works

Let `Eₙ` be the elliptic curve `y² = x³ − n²x`.

1. `n` is congruent exactly when `Eₙ(ℚ)` has positive rank.
2. **Weak BSD** says that this rank is the order of vanishing of `L(Eₙ, s)` at `s = 1`. So `n` is congruent exactly when `L(Eₙ, 1) = 0`.
3. **Tunnell's formula** says that `L(Eₙ, 1)` is a nonzero multiple of `(2·#A − #B)²` for odd `n`, and of `(2·#C − #D)²` for even `n`. So it vanishes exactly when the criterion holds.

## Whose work this is

- **Weak BSD over ℚ** is OpenAI's theorem [`WeierstrassCurve.Affine.Rat.weakBSD`](https://github.com/openai/math/pull/10).
- **Tunnell's formula** for every squarefree `n` was formalized by Richard Morley-Smith in the [`tau-track`](https://github.com/rmorleysmith/morley-smith-workshop/tree/f6407b6d/tau-track) development, which builds on [TauCeti](https://github.com/TauCetiProject/TauCeti).
- **Their combination** was described by Morley-Smith on 20 December 2026, [at the level of statements](https://github.com/rmorleysmith/morley-smith-workshop/blob/55380916/docs/BSD-COMBINED.md): under weak BSD, the formula decides which numbers are congruent. The same document notes that a single Lean proof needs one side to be ported.
- **This repository** does that port and gives the single proof. The two sides were written for different versions of Lean and Mathlib, so the parts of `tau-track` and TauCeti that the formula needs (about 1,900 files) were ported from Lean 4.37.0-rc1 to Lean 4.34.1, the version of OpenAI's proof. [`Counts.lean`](TunnellPort/Counts.lean) matches the solution counts, [`Reduction.lean`](TunnellPort/Reduction.lean) derives the four theorems from weak BSD, and [`Unconditional.lean`](TunnellPort/Unconditional.lean) removes that hypothesis.

The port and the new files were written with AI agents (Claude Opus 5.6 and GPT 6.3), under my direction.

## Verification

The four theorems use only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, `native_decide` or extra hypothesis.

| Check | Result |
| --- | --- |
| Lean 4.34.1, whole project | builds without error (25,666 jobs); `Axioms.lean` lists the three axioms |
| [`con-leche`](https://github.com/leanprover/con-leche), exported proof | accepted, 499,622 declarations |
| [`nanoda`](https://github.com/ammkrn/nanoda_lib), exported proof | accepted, 522,413 declarations |

The two checkers are independent of Lean's own kernel. The proof they checked goes down to the axioms, OpenAI's proof and the parts of Mathlib used included. It joins two exports: ours, and [Andrew Sutherland's export](https://math.mit.edu/~drew/openai-bsd/) of OpenAI's proof, built from the same commit. The logs are in [`verification/`](verification).

## Reproducing the proof

You need [Elan](https://github.com/leanprover/elan), 16 GB of memory and about 50 GB of free disk. OpenAI's proof alone has 14,694 modules and 2.1 million lines. On a 12-thread desktop under Linux, 13,300 of them took two and a half hours to build. Windows was about four times slower.

```sh
git clone --recurse-submodules https://github.com/Tariolle/tunnell-criterion
cd tunnell-criterion
lake exe cache get
sudo sysctl -w vm.max_map_count=1048576   # Linux only
lake build TunnellPort.Unconditional
lake env lean Axioms.lean                 # prints the statements and the axioms
```

The last two commands load the whole proof, which is more files than Linux lets one program map by default: without the `sysctl` line they stop with `failed to read file`. Each took about ten minutes. To check only the port, without OpenAI's proof, run `lake build TunnellPort.Reduction`: it proves the same theorems with weak BSD as a hypothesis.

## License

Released under [Apache 2.0](LICENSE), like all its sources. [NOTICE.md](NOTICE.md) lists them and what was changed.
