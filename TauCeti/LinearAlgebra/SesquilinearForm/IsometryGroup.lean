/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Pi


/-!
For a sesquilinear form `B : M →ₛₗ[I₁] M →ₛₗ[I₂] N`, this file defines

* the *isometry group* `B.isometryGroup`, the linear automorphisms `e` of `M` with
  `B (e x) (e y) = B x y`;
* the *similitude group* `B.similitudeGroup S`, the pairs `(e, λ)` of a linear automorphism `e`
  of `M` and a unit `λ` of a monoid `S` acting on `N`, with `B (e x) (e y) = λ • B x y`.
* the additive group `B.skewAdjointAddSubgroup` of the endomorphisms `X` of `M` with
  `B (X x) y = -B x (X y)`.

For a nondegenerate hermitian form `h` on a module `V` over a quadratic étale algebra `E/F`, with
`S = F`, these are the groups of rational points of the unitary group `U(V)` and of the unitary
similitude group `GU(V)`. For a symmetric or alternating bilinear form they are the orthogonal
and symplectic groups and their similitude groups.

The similitude group records the multiplier `λ` as data, rather than as a property of `e`: the
two projections are the homomorphisms `LinearMap.similitudeToLinearEquiv` and
`LinearMap.similitudeMultiplier`, and an element is determined by both together
(`LinearMap.similitudeGroup_ext`). The action alone determines the multiplier once `B` is
nonzero and `S` is a cancellative ring acting on `N` without torsion
(`LinearMap.similitudeToLinearEquiv_injective`), but not for the zero form, for instance on the
zero module: then every unit is a multiplier
(`LinearMap.similitudeMultiplier_surjective_of_eq_zero`). This is why the rank-zero unitary
similitude group `GU(0)` is `Sˣ` rather than trivial.

* `LinearMap.isometryGroup`: the isometry group of a sesquilinear form.
* `LinearMap.similitudeGroup`: the similitude group, with multipliers in `Sˣ`.
* `LinearMap.similitudeToLinearEquiv`, `LinearMap.similitudeMultiplier`: the action and the
  multiplier of a similitude, as group homomorphisms.
* `LinearMap.isometryToSimilitude`: an isometry is a similitude of multiplier `1`.
* `LinearMap.skewAdjointAddSubgroup`: the endomorphisms `X` with `B (X x) y = -B x (X y)`, the
  infinitesimal counterpart of the isometry group.

* `LinearMap.range_isometryToSimilitude`: the isometries are exactly the similitudes of
  multiplier `1`.
* `LinearMap.isometryGroup_neg`, `LinearMap.similitudeGroup_neg`: the forms `B` and `-B` have the
  same isometries and the same similitudes.
* `LinearMap.similitudeToLinearEquiv_injective`: for a nonzero form, with multipliers in a
  cancellative ring acting on `N` without torsion, a similitude is determined by its action.
* `LinearMap.similitudeMultiplier_surjective_of_eq_zero`: for the zero form every unit is a
  multiplier.
* `LinearMap.neg_mem_isometryGroup`: negation is an isometry of every form.
* `LinearMap.mem_skewAdjointAddSubgroup_iff_basis`: skew-adjointness can be checked on a basis.

For a bilinear form `B : LinearMap.BilinForm R M`, the module
`TauCeti.LinearAlgebra.BilinearForm.Isometry` develops an API for `B.isometryGroup` specific to
bilinear forms.

* E. Eischen, M. Harris, J.-S. Li and C. Skinner, *p-adic L-functions for unitary groups*,
  Forum Math. Pi 8 (2020), §4.1.1.
-/

public section

namespace LinearMap

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

section AddCommMonoid

variable [AddCommMonoid N] [Module R N] {I₁ I₂ : R →+* R} (B : M →ₛₗ[I₁] M →ₛₗ[I₂] N)

/-! ### The isometry group -/

/-- The isometry group of a sesquilinear form `B`: the linear automorphisms `e` of `M` with
`B (e x) (e y) = B x y`. For a hermitian form on a module `V` over a quadratic étale algebra this
is the unitary group `U(V)`. -/
def isometryGroup : Subgroup (M ≃ₗ[R] M) where
  carrier := {e | ∀ x y, B (e x) (e y) = B x y}
  one_mem' _ _ := rfl
  mul_mem' {e f} he hf x y := (he (f x) (f y)).trans (hf x y)
  inv_mem' {e} he x y := by
    simpa using (he (e.symm x) (e.symm y)).symm

variable {B} in
/-- A self-equivalence lies in the isometry group exactly when it preserves `B` on every pair of
vectors. -/
@[simp]
theorem mem_isometryGroup_iff {e : M ≃ₗ[R] M} :
    e ∈ B.isometryGroup ↔ ∀ x y, B (e x) (e y) = B x y := Iff.rfl

/-! ### The similitude group -/

variable (S : Type*) [Monoid S] [DistribMulAction S N]

end AddCommMonoid

section AddCommGroup

variable [AddCommGroup N] [Module R N] {I₁ I₂ : R →+* R} (B : M →ₛₗ[I₁] M →ₛₗ[I₂] N)

end AddCommGroup

end LinearMap

/-! ### Skew-adjoint endomorphisms -/

namespace LinearMap

variable {R M N : Type*} [CommSemiring R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {I₁ I₂ : R →+* R} (B : M →ₛₗ[I₁] M →ₛₗ[I₂] N)

/-! ### Negation -/

end LinearMap
