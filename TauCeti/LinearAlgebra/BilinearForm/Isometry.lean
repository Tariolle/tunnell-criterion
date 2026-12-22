/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.Algebra.Group.Subgroup.Map
public import Mathlib.Algebra.Module.Equiv.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Isometry.Basic
public import Mathlib.LinearAlgebra.Matrix.Ideal
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.LinearAlgebra.Matrix.Alternating.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.Ideal.BigOperators
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import TauCeti.LinearAlgebra.SesquilinearForm.IsometryGroup
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
public import Backport.Patch.Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Endomorphism
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.Rank
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic


/-!
An endomorphism `f` of a module `M` is an *isometry* of a bilinear form `B` when
`B (f x) (f y) = B x y`. The isometry group of `B` is `LinearMap.isometryGroup B`, the isometry
group of `B` as a sesquilinear form, defined in
`TauCeti.LinearAlgebra.SesquilinearForm.IsometryGroup`. This file links it to the predicate
`TauCeti.BilinForm.IsIsometry` from the dependency-light module
`TauCeti.LinearAlgebra.BilinearForm.Isometry.Basic` (`LinearMap.BilinForm.mem_isometryGroup`) and
adds the bilinear-specific API a consumer of the group needs: a Gram-matrix criterion, the resulting
constraint `(det f) ^ 2 = 1`, functoriality in the module and in the base ring, and stability of
orthogonal complements.

Mathlib has the notion in three forms: as a bundled map, `B₁ →bᵢ B₂`, as a bundled equivalence,
`LinearMap.BilinForm.IsometryEquiv B₁ B₂`, and as the unbundled predicate `LinearMap.IsOrthogonal`
over a commutative ring, which `TauCeti.BilinForm.IsIsometry` agrees with by `Iff.rfl`. The
predicate here is stated over a commutative semiring and an additive commutative monoid. The bridge
to the bundled map (`TauCeti.BilinForm.IsIsometry.toIsometry`,
`TauCeti.BilinForm.isIsometry_toLinearMap`) lives with the predicate; the bridge to the bundled
equivalence is `LinearMap.BilinForm.isometryGroupEquivIsometryEquiv` here, an equivalence of *types*
between the subgroup and `B.IsometryEquiv B`. The group structure on the isometric automorphisms,
needed as soon as one wants subgroups of it, group homomorphisms into it, or a group action, none of
which a bare type of bundled equivalences provides, comes from the subgroup
`LinearMap.isometryGroup B`. What this file adds is this equivalence with `B.IsometryEquiv B`, the
automatic-invertibility theorem below, which turns "preserves `B`" on an endomorphism one already
has into membership of the group, and the bilinear API above.

Two statements are worth singling out.

* Over an integral domain, isometries of a left-separating form on a finite free module are
  *automatically* invertible, so they already form elements of the group
  (`TauCeti.BilinForm.IsIsometry.toIsometryGroup`, `TauCeti.BilinForm.IsIsometry.bijective`):
  preserving `B` forces `(det f) ^ 2 = 1`, so `det f` is a unit. For a `ℤ`-lattice this says that a
  form-preserving endomorphism of the lattice already lies in the arithmetic group `Aut(V, Q)`,
  which is how such an automorphism usually presents itself — as an integer matrix satisfying
  `Aᵀ * G * A = G`.
* Base change along an algebra `R → A` is a group homomorphism
  `Aut(M, B) →* Aut(A ⊗[R] M, B_A)` (`LinearMap.BilinForm.isometryGroupBaseChange`). For `R = ℤ` and
  `A = ℂ` this is the action of `Aut(V, Q)` on the complexification of the lattice. When `Q` is
  preserved by monodromy, the monodromy of a variation of Hodge structure acts through this map.

* `LinearMap.BilinForm.isometryGroupEquivIsometryEquiv`: the isometry group as a type, equivalent to
  Mathlib's self-isometries `B.IsometryEquiv B`.
* `Module.Basis.isometryEquivOfToMatrixEq`: two bilinear forms with the same matrix in some bases
  are isometric.
* `LinearMap.BilinForm.specialIsometryGroup`: the determinant-one isometry group of `B`.
* `LinearMap.BilinForm.isometryDet`: the determinant of an isometry, as a homomorphism to `Rˣ`.
* `TauCeti.BilinForm.IsIsometry.toIsometryGroup`: an isometry of a left-separating form on a finite
  free module over an integral domain, as an element of the isometry group.
* `LinearMap.BilinForm.isometryGroupBaseChange`: base change of isometries, as a group homomorphism.
* `LinearMap.BilinForm.specialIsometryGroupBaseChange`: base change of determinant-one isometries.
* `LinearMap.BilinForm.isometryGroupCongr`: transport of the isometry group along a linear
  equivalence.
* `LinearMap.BilinForm.specialIsometryGroupCongr`: the corresponding transport of its
  determinant-one subgroup.

* `TauCeti.BilinForm.isIsometry_iff_toMatrix`: the Gram-matrix criterion `Aᵀ * G * A = G`.
* `TauCeti.BilinForm.isIsometry_toLin_iff_mem_isometryMatrices`: the same criterion, as
  membership of a matrix in `Matrix.isometryMatrices` of the Gram matrix.
* `TauCeti.BilinForm.IsIsometry.det_sq_eq_one`: `(det f) ^ 2 = 1` for an isometry of a form whose
  Gram determinant is a non-zero-divisor.
* `TauCeti.BilinForm.IsIsometry.det_eq_one_of_isSquare`: over a linearly ordered ring, an isometry
  of a left-separating form that is the square of an endomorphism has determinant `1`.
* `TauCeti.BilinForm.IsIsometry.toMatrix_mem_symplecticGroup`: the matrix of an isometry in a
  basis in which `B` has the standard symplectic matrix `Matrix.J` is symplectic.
* `TauCeti.BilinForm.IsIsometry.det_eq_one_of_isAlt`: an isometry of a nondegenerate alternating
  form on a vector space has determinant `1` (by convention when the space is
  infinite-dimensional).
* `LinearMap.BilinForm.Isometry.injective`: an isometric embedding of a left-separating form is
  injective.
* `TauCeti.BilinForm.IsIsometry.bijective`: over an integral domain, an isometry of a
  left-separating form on a finite free module is bijective.
* `TauCeti.BilinForm.IsIsometry.map_orthogonal`: a surjective isometry carries `B`-orthogonal
  complements to `B`-orthogonal complements.
* `LinearMap.BilinForm.equivalent_of_toMatrix_eq_isotropic`: binary forms with Gram matrices
  `!![0, β; β, γ]` and `!![0, β; β, 2tμβ + μ²γ]`, for a unit `μ`, are isometric.

The API is laid out by hypothesis strength: the imported predicate and elementary bridge to
Mathlib, the group, transport along a linear equivalence, the Gram-matrix criterion, and base
change need only a `CommSemiring` and additive monoids, which is where every Mathlib ingredient
they consume is stated; injectivity needs subtraction in `M`; the determinant results need `M` to
be an additive group over a `CommRing`; the automatic invertibility of an isometry of a
left-separating form needs an integral domain and a finite free module; determinant one for an
isometry of a nondegenerate alternating form needs a field, over which such a form has a symplectic
basis.

This is the bilinear-form counterpart of `TauCeti.QuadraticMap.orthogonalGroup` in
`TauCeti/LinearAlgebra/QuadraticForm/OrthogonalGroup/Basic.lean`, whose API it follows; for a
quadratic form `Q` over a ring in which `2` is a regular scalar the orthogonal group of `Q` is the
isometry group of `Q.polarBilin`,
`TauCeti.QuadraticMap.orthogonalGroup_eq_isometryGroup_polarBilin`.
-/

public section

/-! ### Isometric embeddings -/

namespace LinearMap.BilinForm.Isometry

variable {R M M' : Type*} [CommSemiring R] [AddCommGroup M] [Module R M] [AddCommGroup M']
  [Module R M'] {B : LinearMap.BilinForm R M} {B' : LinearMap.BilinForm R M'}

end LinearMap.BilinForm.Isometry

namespace TauCeti

open Module
open LinearMap (BilinForm)
open scoped Matrix TensorProduct

namespace BilinForm

section CommSemiring

variable {R M M' : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid M']
  [Module R M']

variable {B : BilinForm R M} {f g : M →ₗ[R] M}

namespace IsIsometry

end IsIsometry

end CommSemiring

end BilinForm

end TauCeti

/-! ### The isometry group

The isometry group `Aut(M, B) ≤ M ≃ₗ[R] M` of a bilinear form `B` is the isometry group
`LinearMap.isometryGroup B` of `B` as a sesquilinear form. The declarations below, specific to
bilinear forms, live in Mathlib's `LinearMap.BilinForm` namespace so that dot notation such as
`B.isometryGroupEquivIsometryEquiv` works on a bilinear form `B`.

For a finite free `ℤ`-module `V` carrying an integral form `Q` this group is the arithmetic group
`Aut(V, Q)`; when `Q` is preserved by monodromy, a variation of Hodge structure has its monodromy
representation land in this group and act on the complexification through
`LinearMap.BilinForm.isometryGroupBaseChange`. -/

namespace LinearMap.BilinForm

open TauCeti.BilinForm
open LinearMap (BilinForm)

section CommSemiring

variable {R M M' : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid M']
  [Module R M'] {B : BilinForm R M}

/-- Membership in the isometry group `Aut(M, B) = LinearMap.isometryGroup B` of a bilinear form is
the isometry predicate. -/
theorem mem_isometryGroup {e : M ≃ₗ[R] M} :
    e ∈ isometryGroup B ↔ IsIsometry B (e : M →ₗ[R] M) :=
  mem_isometryGroup_iff.trans isIsometry_iff.symm

section Congr

end Congr

end CommSemiring

end LinearMap.BilinForm

namespace TauCeti

open Module
open LinearMap (BilinForm)
open scoped Matrix TensorProduct

namespace BilinForm

section CommSemiring

variable {R M M' : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid M']
  [Module R M']

variable {B : BilinForm R M} {f g : M →ₗ[R] M}

/-! ### The Gram-matrix criterion -/

section Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {B' : BilinForm R M'}

end Matrix

/-! ### Base change -/

section BaseChange

variable (A : Type*) [CommSemiring A] [Algebra R A]

end BaseChange

end CommSemiring

end BilinForm

end TauCeti

namespace LinearMap.BilinForm

open TauCeti.BilinForm
open LinearMap (BilinForm)
open scoped TensorProduct

section BaseChange

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  (A : Type*) [CommSemiring A] [Algebra R A]

end BaseChange

end LinearMap.BilinForm

namespace TauCeti

open Module
open LinearMap (BilinForm)
open scoped Matrix TensorProduct

namespace BilinForm

section AddCommGroup

variable {R M : Type*} [CommSemiring R] [AddCommGroup M] [Module R M]
  {B : BilinForm R M} {f : M →ₗ[R] M}

end AddCommGroup

/-! ### Determinants -/

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {B : BilinForm R M}
  {f : M →ₗ[R] M}

section Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace IsIsometry

end IsIsometry

end Matrix

section UnitDeterminant

variable [Module.Free R M] [Module.Finite R M]

namespace IsIsometry

/-- An isometry whose underlying endomorphism has unit determinant, as an element of the isometry
group. -/
noncomputable def toIsometryGroupOfIsUnitDet (hf : IsIsometry B f)
    (hdet : IsUnit (LinearMap.det f)) : B.isometryGroup :=
  ⟨LinearMap.equivOfIsUnitDet hdet,
    LinearMap.BilinForm.mem_isometryGroup.mpr
      (isIsometry_iff.mpr fun x y => by simpa using hf.apply x y)⟩

end IsIsometry

end UnitDeterminant

section SeparatingLeft

variable [IsDomain R] [Module.Free R M] [Module.Finite R M]

namespace IsIsometry

end IsIsometry

end SeparatingLeft

section LinearOrder

variable [LinearOrder R] [IsStrictOrderedRing R] [Module.Free R M] [Module.Finite R M]

end LinearOrder

end CommRing

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {B : BilinForm K V} {f : V →ₗ[K] V}

end Field

end BilinForm

end TauCeti

/-! ### The determinant-one isometry group

These declarations live in Mathlib's `LinearMap.BilinForm` namespace so that dot notation such as
`B.specialIsometryGroup` works on a bilinear form `B`. -/

namespace LinearMap.BilinForm

open Module TauCeti.BilinForm
open LinearMap (BilinForm)
open scoped TensorProduct

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {B : BilinForm R M}

/-- The determinant-one isometry group of a bilinear form.

The determinant is Mathlib's `LinearEquiv.det`, which is `1` by convention on a module that is not
finite free; on such a module this subgroup is therefore all of `isometryGroup B`. -/
noncomputable def specialIsometryGroup (B : BilinForm R M) : Subgroup (M ≃ₗ[R] M) :=
  isometryGroup B ⊓ (LinearEquiv.det (R := R) (M := M)).ker

/-- A self-equivalence lies in the special isometry group exactly when it is an isometry of
determinant one. -/
@[simp]
theorem mem_specialIsometryGroup_iff {e : M ≃ₗ[R] M} :
    e ∈ specialIsometryGroup B ↔ e ∈ isometryGroup B ∧ LinearEquiv.det e = 1 :=
  Iff.rfl

section Congr

variable {M' : Type*} [AddCommGroup M'] [Module R M']

end Congr

section BaseChange

variable (A : Type*) [CommRing A] [Algebra R A] [Module.Free R M] [Module.Finite R M]

end BaseChange

end CommRing

end LinearMap.BilinForm

/-! ### Binary forms with an isotropic basis vector -/

namespace LinearMap.BilinForm

open Module
open LinearMap (BilinForm)

variable {R M M' : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M']
  [Module R M']

end LinearMap.BilinForm
