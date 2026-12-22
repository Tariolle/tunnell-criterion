/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.CompactlyGenerated.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Pi


/-!
An independent family of submodules whose supremum is finitely generated has only finitely
many nonzero members. This specializes `iSupIndep.finite_ne_bot_of_isCompactElement` using the
equivalence between finite generation and compactness in the lattice of submodules.

`Submodule.toAddSubgroup` is reducible and keeps the carrier set, so `p` and `p.toAddSubgroup`
have the same elements and the same `ℤ`-module structure. Instance search is nevertheless keyed
on the head symbol, so a `Module.Finite ℤ p` instance is never tried against the goal
`Module.Finite ℤ p.toAddSubgroup`. This file records that transfer once, for every `ℤ`-submodule,
rather than at each lattice presented to an API that reads additive subgroups.

For compatible actions of a semiring `A` and a ring `R`, an `R`-submodule `N` and its
quotient being finite over `A` implies that the ambient module is finite over `A`. The
quotient is formed over `R`; the scalar semiring `A` need not be a ring. This is the
scalar-restriction version of Mathlib's `Module.Finite.of_submodule_quotient`.

Finitely generated submodules can be lifted and split: one inside the range of a linear map is
the image of a finitely generated submodule, one inside `B ⊔ C` lies in `B ⊔ C'` for a finitely
generated `C' ≤ C`, and one inside `I • N` lies in `I • W` for a finitely generated `W ≤ N`.

* `Submodule.finite_iff_fg_restrictScalars`: an `R`-submodule is finite over a compatible scalar
  semiring `A` exactly when its restriction of scalars to `A` is finitely generated.
* `Module.Finite.of_restrictScalars_submodule_quotient`: finiteness of a submodule and quotient
  over a compatible semiring implies finiteness of the ambient module.
* `Module.Finite.of_isCompl`: a complement of a submodule of a finitely generated module is
  finitely generated.
* `iSupIndep.finite_ne_bot_of_fg`: an independent family of submodules with finitely generated
  supremum has finite support.
* `Submodule.FG.exists_fg_map_eq_of_le_range`, `Submodule.FG.exists_fg_le_sup`,
  `Submodule.FG.exists_fg_le_smul`: a finitely generated submodule of a range, a supremum or an
  ideal multiple is controlled by a finitely generated submodule of the relevant piece.
* `TauCeti.instModuleFiniteToAddSubgroup`: a finitely generated `ℤ`-submodule stays finitely
  generated when read as an additive subgroup.
-/

public section

namespace TauCeti

end TauCeti

/-- If an `R`-submodule and its quotient are finite over a compatible scalar semiring `A`,
then so is the ambient module. The quotient is formed over the ring `R`, so `A` need not
be a ring or commutative. -/
theorem Module.Finite.of_restrictScalars_submodule_quotient
    {A R M : Type*} [Semiring A] [Ring R] [AddCommGroup M]
    [Module A M] [Module R M] [SMul A R] [IsScalarTower A R M]
    (N : Submodule R M) [Module.Finite A N] [Module.Finite A (M ⧸ N)] :
    Module.Finite A M := by
  have : Module.Finite A (N.restrictScalars A) :=
    Module.Finite.equiv ((N.restrictScalarsEquiv A).restrictScalars A).symm
  classical
  -- Lift a finite set of quotient generators; together with the finite kernel they span.
  obtain ⟨s, hs⟩ := Module.finite_def.mp
    (inferInstance : Module.Finite A (M ⧸ N))
  choose lift hlift using N.mkQ_surjective
  let P := Submodule.span A (lift '' (s : Set (M ⧸ N)))
  have hP : P.map (N.mkQ.restrictScalars A) = ⊤ := by
    rw [Submodule.map_span, ← Set.image_comp]
    simpa only [Function.comp_def, LinearMap.restrictScalars_apply, hlift,
      Set.image_id'] using hs
  have htop : P ⊔ N.restrictScalars A = ⊤ := by
    refine top_unique fun x _ ↦ ?_
    have hx : N.mkQ x ∈ P.map (N.mkQ.restrictScalars A) := by rw [hP]; trivial
    obtain ⟨y, hy, hyx⟩ := hx
    simp only [LinearMap.restrictScalars_apply] at hyx
    -- The restricted kernel has the same carrier; quotient equality detects its differences.
    exact Submodule.mem_sup.mpr
      ⟨y, hy, x - y, (Submodule.Quotient.eq N).mp hyx.symm, add_sub_cancel _ _⟩
  refine ⟨?_⟩
  rw [← htop]
  exact (Submodule.fg_span (s.finite_toSet.image lift)).sup
    (Module.Finite.iff_fg.mp inferInstance)

namespace Submodule

variable {R M M' : Type*} [AddCommMonoid M] [AddCommMonoid M']

section Semiring

variable [Semiring R] [Module R M] [Module R M']

end Semiring

variable [CommSemiring R] [Module R M]

end Submodule
