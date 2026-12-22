/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li, Taylor Dupuy, Thomas Tucker, Zhuoran Wang
-/
module

public import Mathlib.Algebra.Module.SpanRank
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Data.Fintype.EquivFin
public import Backport.Patch.Mathlib.Algebra.MonoidAlgebra.Defs
public import Backport.Patch.Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Pi
public import Backport.Patch.Mathlib.RingTheory.Ideal.Maps
public import Backport.Patch.Mathlib.SetTheory.Cardinal.Finite
public import Backport.Patch.Mathlib.SetTheory.Ordinal.Arithmetic


/-!
For a finitely generated submodule, its least number of generators is at most `n` exactly
when it has a generating family indexed by `Fin n`; a shorter family can be padded with
zeros.

If `p ≤ q` are submodules with `p` finitely generated, the `spanFinrank` of `q` is bounded by
those of `p` and the image of `q` in `M ⧸ p`. When `q` is finitely generated, this bounds its
least number of generators: generators of `p` together with lifts of generators of the image
generate `q`. For a non-finitely-generated submodule, `spanFinrank` is defined to be `0`.

* `Submodule.FG.spanFinrank_le_iff_exists_fin_generating_family`: `p.spanFinrank ≤ n` exactly
  when `p` is spanned by a family indexed by `Fin n`.
* `Submodule.spanFinrank_span_list_le_length`: the span of a list needs at most as many
  generators as the list's length.
* `Submodule.spanFinrank_restrictScalars_eq`: restricting scalars along a surjective
  `algebraMap` preserves `spanFinrank`.
* `Submodule.spanFinrank_le_spanFinrank_map_mkQ_add_spanFinrank`: for `p ≤ q` with `p`
  finitely generated, `q.spanFinrank ≤ (q.map p.mkQ).spanFinrank + p.spanFinrank`.

* The bound through a quotient is the generator-lifting step in the proof of
  [Stacks Project, Lemma 10.106.7](https://stacks.math.columbia.edu/tag/00NU). It is ported from
  T. Dupuy, T. Tucker and Z. Wang,
  [pcfawd-formalization](https://github.com/tdupu/pcfawd-formalization) at commit
  `9a20b3f351446d64e6015d704198bc71c7002008` (Apache-2.0),
  `lean/Pcf/Bounding/PrincipalQuotientRegular.lean`, and generalizes its
  `Pcf.spanFinrank_maximalIdeal_le_add_one_of_principal_kernel` from a principal kernel and the
  maximal ideal of a local ring to any submodules `p ≤ q` with `p` finitely generated.
-/

public section

namespace Submodule

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

section RestrictScalars

variable {R S : Type*} {M : Type u} [CommSemiring R] [Semiring S] [AddCommMonoid M]
  [Algebra R S] [Module R M] [Module S M] [IsScalarTower R S M]

/-- Along a surjective `algebraMap R S`, restricting scalars does not change the least number of
generators of an `S`-submodule. -/
theorem spanFinrank_restrictScalars_eq (H : Function.Surjective (algebraMap R S))
    (N : Submodule S M) : (N.restrictScalars R).spanFinrank = N.spanFinrank := by
  rw [spanFinrank, spanFinrank, spanRank_restrictScalars_eq H]

end RestrictScalars

end Submodule

namespace Submodule

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

end Submodule
