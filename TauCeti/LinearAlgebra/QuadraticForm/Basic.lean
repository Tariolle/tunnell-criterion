/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs


/-!
This file records elementary consequences of the quadratic-map axioms.

* `QuadraticMap.codRestrict`: a quadratic map whose values lie in a submodule, regarded as
  taking values in that submodule.

* `QuadraticMap.Anisotropic.comp`: injective pullback preserves anisotropy.
* `QuadraticMap.anisotropic_smul_iff`: scaling by a unit preserves anisotropy.
* `QuadraticMap.nontrivial_of_ne_zero`: the source of a nonzero quadratic map is nontrivial.
* `QuadraticMap.map_sum_of_pairwise_isOrtho`: a quadratic map is additive across a finite sum of
  pairwise `Q`-orthogonal vectors.
* `QuadraticMap.isRefl_polarBilin`: the polar bilinear map of any quadratic map is reflexive.
* `QuadraticMap.isSymm_polarBilin`: the polar bilinear form of a scalar-valued quadratic map is
  symmetric.
* `QuadraticMap.polar_eq_two_nsmul_associated`: when `2` is invertible, the polar form is twice
  the associated bilinear map.
* `QuadraticMap.ext_of_span_range_eq_top`: agreement on a spanning linear image determines a
  quadratic map, giving uniqueness of scalar extensions.
* `QuadraticMap.comp_mem_span_range_comp`, `QuadraticMap.comp_mem_span_range_comp_iff`:
  precomposition with a linear map carries spans of quadratic maps into spans, and with a linear
  equivalence identifies them.
* `RingEquiv.congrPiQuadraticForm`: additive equivalence of coordinate quadratic forms induced by
  a ring isomorphism of scalars, preserving scalar multiplication and anisotropy.

* Mathlib's `QuadraticMap.ofPolar` for codomain restriction.
-/

public section

namespace QuadraticMap

section CodRestrict

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

end CodRestrict

/-- Scaling a quadratic map by a unit does not change its anisotropy. -/
@[simp]
theorem anisotropic_smul_iff {S R M N : Type*} [Monoid S] [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [DistribMulAction S N] [SMulCommClass S R N] {a : S} (ha : IsUnit a)
    (Q : QuadraticMap R M N) :
    (a • Q).Anisotropic ↔ Q.Anisotropic := by
  simp only [Anisotropic, smul_apply, ha.smul_eq_zero]

/-- The polar bilinear form of a scalar-valued quadratic map is symmetric. -/
theorem isSymm_polarBilin {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) : LinearMap.BilinForm.IsSymm Q.polarBilin :=
  ⟨fun x y ↦ polar_comm Q x y⟩

section SpanningImage

variable {R A M U D : Type*} [CommSemiring R] [CommSemiring A]
  [AddCommMonoid M] [Module R M] [AddCommMonoid U] [Module R U] [Module A U]
  [AddCancelCommMonoid D] [Module A D]

end SpanningImage

section Span

variable {R M N P ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [AddCommMonoid P] [Module R P] {Q : ι → QuadraticMap R N P}
  {Q' : QuadraticMap R N P}

end Span

end QuadraticMap

namespace RingEquiv

section CommSemiring

variable {R S : Type*} [CommSemiring R] [CommSemiring S] (ι : Type*)

end CommSemiring

end RingEquiv
