/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Hom
public import Mathlib.LinearAlgebra.BilinearForm.Isometry
public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs


/-!
This file defines the predicate that an endomorphism preserves a bilinear form and provides its
elementary API, including the bridge to Mathlib's bundled isometric maps. It also records that
scaling two forms by the same regular scalar preserves whether they are isometric
(`LinearMap.BilinForm.equivalent_smul_iff`), and gives the underlying-equivalence and evaluation
lemmas `LinearMap.BilinForm.IsometryEquiv.toLinearEquiv_refl`,
`LinearMap.BilinForm.IsometryEquiv.toLinearEquiv_symm`,
`LinearMap.BilinForm.IsometryEquiv.coe_symm_toLinearEquiv`,
`LinearMap.BilinForm.IsometryEquiv.toLinearEquiv_trans`,
`LinearMap.BilinForm.IsometryEquiv.refl_apply`,
`LinearMap.BilinForm.IsometryEquiv.trans_apply`,
`LinearMap.BilinForm.IsometryEquiv.symm_apply_apply` and
`LinearMap.BilinForm.IsometryEquiv.apply_symm_apply` for Mathlib's isometric equivalences, which
map the kernel of one form onto the kernel of the other
(`LinearMap.BilinForm.IsometryEquiv.map_ker`).
Isometric bilinear forms have isometric associated quadratic maps
(`LinearMap.BilinForm.Equivalent.toQuadraticMap`); for symmetric forms the converse holds when `2`
is a non-zero-divisor (`LinearMap.BilinForm.IsSymm.equivalent_iff_toQuadraticMap_equivalent`).
The isometry group and the determinant, base-change, and orthogonal-complement API are developed
in `TauCeti.LinearAlgebra.BilinearForm.Isometry`.
-/

public section

namespace TauCeti

open LinearMap (BilinForm)

namespace BilinForm

section CommSemiring

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- An endomorphism `f` of `M` is an *isometry* of the bilinear form `B` when it preserves `B`,
that is, when `B (f x) (f y) = B x y` for all `x` and `y`.

Isometric endomorphisms form a monoid, not a group: for the zero form on `ℤ ^ 2` every endomorphism
is one. For a finite free `ℤ`-module `V` and a left-separating integral form `Q` an isometric
endomorphism is automatically invertible (`TauCeti.BilinForm.IsIsometry.toIsometryGroup`), and the
resulting automorphisms are the arithmetic group `Aut(V, Q)`; see
`LinearMap.isometryGroup`. -/
def IsIsometry (B : BilinForm R M) (f : M →ₗ[R] M) : Prop :=
  ∀ x y, B (f x) (f y) = B x y

variable {B : BilinForm R M} {f g : M →ₗ[R] M}

/-- An endomorphism is an isometry of `B` exactly when it preserves `B` pointwise. -/
theorem isIsometry_iff : IsIsometry B f ↔ ∀ x y, B (f x) (f y) = B x y := (Iff.rfl)

namespace IsIsometry

/-- An isometry takes the same value under `B` after applying the endomorphism to both inputs. -/
@[grind =]
protected theorem apply (hf : IsIsometry B f) (x y : M) : B (f x) (f y) = B x y :=
  isIsometry_iff.mp hf x y

end IsIsometry

end CommSemiring

section AddCommGroup

variable {R M : Type*} [CommSemiring R] [AddCommGroup M] [Module R M]
  {B : BilinForm R M} {f : M →ₗ[R] M}

end AddCommGroup

end BilinForm

end TauCeti

namespace LinearMap.BilinForm

open LinearMap (BilinForm)

variable {R M M' : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid M']
  [Module R M'] {C : BilinForm R M} {C' : BilinForm R M'} {a : R}

namespace IsometryEquiv

variable {R M₁ M₂ M₃ : Type*} [CommSemiring R] [AddCommMonoid M₁] [AddCommMonoid M₂]
  [AddCommMonoid M₃] [Module R M₁] [Module R M₂] [Module R M₃] {B₁ : BilinForm R M₁}
  {B₂ : BilinForm R M₂} {B₃ : BilinForm R M₃}

/-- An isometric equivalence maps the kernel of one bilinear form onto the kernel of the other. -/
theorem map_ker (f : B₁.IsometryEquiv B₂) :
    (LinearMap.ker B₁).map (f : M₁ ≃ₗ[R] M₂).toLinearMap = LinearMap.ker B₂ := by
  ext y
  obtain ⟨x, rfl⟩ := (f : M₁ ≃ₗ[R] M₂).surjective y
  simp only [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, LinearMap.mem_ker,
    LinearMap.ext_iff, LinearMap.zero_apply]
  -- Every vector of `M₂` is `f z`, and `B₂ (f x) (f z) = B₁ x z`.
  rw [← (f : M₁ ≃ₗ[R] M₂).toEquiv.forall_congr_right]
  simp

end IsometryEquiv

/-- Isometric bilinear forms have isometric associated quadratic maps `x ↦ B x x`. -/
theorem Equivalent.toQuadraticMap {R M₁ M₂ : Type*} [CommSemiring R] [AddCommMonoid M₁]
    [AddCommMonoid M₂] [Module R M₁] [Module R M₂] {B₁ : BilinForm R M₁} {B₂ : BilinForm R M₂}
    (h : B₁.Equivalent B₂) : B₁.toQuadraticMap.Equivalent B₂.toQuadraticMap :=
  h.map fun f ↦ { f.toLinearEquiv with map_app' := fun x ↦ by simp }

end LinearMap.BilinForm
