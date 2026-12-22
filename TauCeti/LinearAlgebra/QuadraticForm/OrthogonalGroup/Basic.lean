/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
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
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.Isometry
public import Mathlib.LinearAlgebra.Reflection
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.LinearAlgebra.SpecialLinearGroup
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Module.Defs
import Mathlib.Data.ZMod.Defs
import TauCeti.LinearAlgebra.QuadraticForm.Radical
import TauCeti.RingTheory.RootsOfUnity.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Isometry
public import Backport.Patch.Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Endomorphism
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.Rank
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic


/-!
Mathlib knows the orthogonal group only in matrix form: `Matrix.orthogonalGroup n R` is the group of
matrices `A` with `Aᵀ * A = 1` (`Matrix.mem_orthogonalGroup_iff'`). Such matrices preserve the
*standard* form `x ↦ ∑ i, x i ^ 2` on `n → R`, and, as soon as `2` is not a zero divisor in `R`,
they are exactly its isometries: evaluating `Q (A x) = Q x` at the basis vectors and their pairwise
sums says that `Aᵀ * A` has unit diagonal and that twice each off-diagonal entry vanishes. In
characteristic two the two notions part company, since there the standard form no longer sees the
off-diagonal entries at all. For an abstract quadratic map `Q : QuadraticMap R M N` the
corresponding group is missing, even though Mathlib does have the individual isometries as
`QuadraticMap.IsometryEquiv Q Q`: what it lacks is the observation that they form a subgroup of the
linear automorphism group `M ≃ₗ[R] M`, and hence a group to act with.

This file supplies that subgroup, together with its determinant-one subgroup and the reflections in
vectors of invertible norm, which fix the kernel of `polar Q v` (the hyperplane `v ^ ⊥` when `2` is
invertible). The orthogonal group is the target of the
twisted-conjugation homomorphism out of the Pin group, so it is the object the Pin/Spin double
covers are stated against, and the reflections are the generators into which the Cartan-Dieudonné
theorem `TauCeti.QuadraticMap.exists_reflectionOrthogonal_list_prod_eq` factors an orthogonal
automorphism. The structural declarations and reflections
defined using an invertible norm hold over an arbitrary commutative ring. The coefficient-spelling
lemmas assume a field, and the second spelling also requires `2 ≠ 0`. The equal-norm dichotomy
and Witt transitivity assume a field in which `2` is nonzero. The
characteristic restriction is not incidental: in characteristic two `polar Q v v = 2 • Q v`
vanishes, so `v` lies in the kernel of `polar Q v`, `reflection Q v` fixes `v`, and it is not a
reflection in a complement of `v`. Over a field it is a transvection when `polar Q v ≠ 0` and the
identity when `polar Q v = 0`; over a general ring it can be the identity in other cases too.

* `TauCeti.QuadraticMap.orthogonalGroup Q`: the `Q`-preserving linear automorphisms of `M`, as a
  subgroup of `M ≃ₗ[R] M`.
* `TauCeti.QuadraticMap.specialOrthogonalGroup Q`: its determinant-one subgroup.
* `QuadraticMap.orthogonalDet Q`: the determinant `O(Q) →* Rˣ`.
* `QuadraticMap.specialOrthogonalWithin Q`: its kernel, the determinant-one subgroup
  regarded as a subgroup of `orthogonalGroup Q` rather than of `M ≃ₗ[R] M`, with
  `QuadraticMap.specialOrthogonalToOrthogonal Q : SO(Q) →* O(Q)` and
  `QuadraticMap.specialOrthogonalWithinEquiv Q` relating the two spellings.
* `QuadraticMap.specialOrthogonalToGeneralLinear Q`: the faithful coordinate inclusion of
  a special orthogonal group into matrix `GL`.
* `QuadraticMap.orthogonalToGeneralLinear Q`: the corresponding faithful coordinate
  inclusion of the full orthogonal group into matrix `GL`.
* `TauCeti.QuadraticMap.reflection Q v`: the reflection in a vector `v` with `Q v` invertible, built
  from Mathlib's `Module.reflection`; it is the reflection in the hyperplane `v ^ ⊥` when `2` is
  invertible.
* `TauCeti.QuadraticMap.reflectionOrthogonal Q v`: the same reflection bundled as an element of
  `orthogonalGroup Q`, so that statements about products of reflections and about the ranges of the
  Pin and Spin actions can name it. `TauCeti.QuadraticMap.reflectionOrthogonal_mul_self` and
  `TauCeti.QuadraticMap.reflectionOrthogonal_inv` are its group-level involution facts.
* `TauCeti.QuadraticMap.reflectionOrthogonalOfNeZero Q v hv`: over a field, the same reflection
  for a vector with `hv : Q v ≠ 0`, for statements quantifying over vectors of nonzero norm, with
  its formula, its fixed vectors, its involution facts
  `TauCeti.QuadraticMap.reflectionOrthogonalOfNeZero_mul_self` and
  `TauCeti.QuadraticMap.reflectionOrthogonalOfNeZero_inv`, and its compatibility with restriction
  to a submodule.
* `QuadraticMap.negOrthogonal Q`: the isometry `x ↦ -x`, as an element of
  `orthogonalGroup Q`.

* `TauCeti.QuadraticMap.polar_apply_of_mem_orthogonalGroup`: an orthogonal automorphism preserves
  polarization and the orthogonality relation
  (`isOrtho_iff_of_mem_orthogonalGroup`). As soon as `2` acts injectively on the target the
  converse holds, `TauCeti.QuadraticMap.mem_orthogonalGroup_iff_polar`, which is the usual
  identification of the isometries of a quadratic form with the isometries of its polar bilinear
  form. At the level of groups this is
  `TauCeti.QuadraticMap.orthogonalGroup_eq_isometryGroup_polarBilin`: `O(Q)` is the isometry group
  `LinearMap.isometryGroup` of `Q.polarBilin`, so the bilinear-form API applies to it. Its
  determinant-one counterpart is
  `TauCeti.QuadraticMap.specialOrthogonalGroupEquivSpecialIsometryGroupPolarBilin`.
* `TauCeti.QuadraticMap.orthogonalGroup.coe_mul_apply` and
  `TauCeti.QuadraticMap.orthogonalGroup.inv_apply_eq_of_apply_eq`: the group operations of
  `orthogonalGroup Q` act on vectors by composition and inversion.
* `TauCeti.QuadraticMap.orthogonalGroupEquivIsometryEquiv`: the underlying set of the orthogonal
  group is Mathlib's type of self-isometries `Q.IsometryEquiv Q`. This is the compatibility with the
  Mathlib vocabulary; the point of `orthogonalGroup` is the group structure, which
  `QuadraticMap.IsometryEquiv` does not carry.
* `QuadraticMap.IsometryEquiv.orthogonalGroupCongr`: isometric quadratic maps have isomorphic
  orthogonal groups. Over an algebraically closed field this is what makes `O(Q)` of a
  nondegenerate form depend only on the rank of `Q`. The transport respects identity, composition,
  and inverses (`QuadraticMap.IsometryEquiv.orthogonalGroupCongr_refl`,
  `QuadraticMap.IsometryEquiv.orthogonalGroupCongr_trans`,
  `QuadraticMap.IsometryEquiv.orthogonalGroupCongr_symm`) and preserves the determinant
  (`QuadraticMap.IsometryEquiv.orthogonalDet_orthogonalGroupCongr`).
* `QuadraticMap.IsometryEquiv.specialOrthogonalGroupCongr`: isometric quadratic maps have isomorphic
  special orthogonal groups as well, functorially and compatibly with the inclusion into the full
  orthogonal group.
* `TauCeti.QuadraticMap.reflection_mem_orthogonalGroup`: the reflection in a vector of invertible
  norm is orthogonal; `TauCeti.QuadraticMap.reflection_mul_self` says it is an involution, and
  `TauCeti.QuadraticMap.reflection_apply_of_isOrtho` that it fixes every vector orthogonal to `v`,
  `TauCeti.QuadraticMap.reflection_smul_eq` that rescaling by a scalar keeping the norm invertible
  does not change it, and `TauCeti.QuadraticMap.det_reflection` computes its determinant on a
  finite free module. In characteristic two it is the transvection
  `y ↦ y + (polar Q v y / Q v) • v` (`TauCeti.QuadraticMap.reflection_apply_of_charTwo`,
  `TauCeti.QuadraticMap.reflectionOrthogonal_apply_of_charTwo`).
  These are the factors in the Cartan-Dieudonné theorem
  `TauCeti.QuadraticMap.exists_reflectionOrthogonal_list_prod_eq` (a field of characteristic not
  two, a nondegenerate form, finite dimension; none of that is assumed here), and the image of the
  Pin group's generating vectors under twisted conjugation.
* `TauCeti.QuadraticMap.reflection_map` and
  `TauCeti.QuadraticMap.orthogonalGroupCongr_reflectionOrthogonal`: an isometric equivalence `e`
  carries the reflection in `v` to the reflection in `e v`; inside `O(Q)` this is the conjugation
  law `g τ_v g⁻¹ = τ_{g v}`, `TauCeti.QuadraticMap.mul_reflectionOrthogonal_mul_inv`.
* `QuadraticForm.polar_div_eq_two_mul_polar_div_polar`: over a field with `2 ≠ 0`, the
  reflection coefficient `polar Q v x / Q v` equals `2 * polar Q v x / polar Q v v`, so the two
  spellings of the reflection in the literature
  (`TauCeti.QuadraticMap.reflection_apply_eq_sub_div` and
  `TauCeti.QuadraticMap.reflection_apply_eq_sub_two_mul_div`) are the same map.
* `QuadraticForm.mixedReflectionFormula_apply_self`: the incorrect mixed convention with
  coefficient `2 * polar Q v v / Q v` sends `v` to `-3 • v`.
* `QuadraticMap.exists_isometryEquiv_apply_eq_of_map_eq`: **Witt transitivity**, the orthogonal
  group acts transitively on the vectors of a fixed nonzero value, by reflecting in `x - y` or in
  `x + y`.
* `QuadraticMap.reflectionTransport`: a specified transport between equal nonzero norm vectors,
  with its one-reflection and two-reflection characteristic equations. No nondegeneracy or
  finite-dimensionality is needed.
* `TauCeti.QuadraticMap.specialOrthogonalGroup_normal`: `SO(Q)` is normal in `O(Q)`, being the
  kernel of the determinant restricted there.
* `TauCeti.QuadraticMap.orthogonalDet_sq`: if the polar form is left-separating on a finite free
  module over a domain, every orthogonal automorphism has determinant squaring to one.
* `TauCeti.QuadraticMap.orthogonalDet_eq_one_or_eq_neg_one`: under the same hypotheses, every
  orthogonal determinant is `1` or `-1`.
* `TauCeti.QuadraticMap.finiteIndex_specialOrthogonalWithin`: under the same hypotheses, `SO(Q)`
  has finite index in `O(Q)`.
* `TauCeti.QuadraticMap.range_orthogonalDet` and
  `TauCeti.QuadraticMap.index_specialOrthogonalWithin`: for a nondegenerate form on a nonzero
  finite-dimensional space over a field of characteristic not two, the determinant takes exactly the
  values `±1`, so `SO(Q)` has index two in `O(Q)`; on the zero space the two coincide,
  `QuadraticMap.specialOrthogonalWithin_eq_top`.
* `TauCeti.QuadraticMap.range_orthogonalGroup_toLinearMap`: on a finite free module over a domain,
  if the polar form separates points, the underlying maps of `O(Q)` are exactly the endomorphisms
  preserving `Q`; `exists_orthogonalGroup_toLinearMap_eq` gives the lift.

`orthogonalGroup` is defined for a `QuadraticMap R M N` valued in an arbitrary module `N`, since
preserving `Q` makes sense at that generality. The file is therefore laid out by hypothesis
strength: the group itself, its identification with `IsometryEquiv`, and its transport along an
isometric equivalence need only a `CommSemiring` and additive monoids; the polarization needs
subtraction in `M` and `N`, since `QuadraticMap.polar` is stated for `[AddCommGroup M]
[AddCommGroup N]`, but still no more than a `CommSemiring`; the determinant needs `M` to be an
additive group over a `CommRing`, and the
reflections need to divide by `Q v` and so are stated for a `QuadraticForm R M`, that is, for
`N = R`. The `ReflectionField` section divides by `Q v` over a field; its second coefficient
spelling also assumes `2 ≠ 0`. The closing Cartan--Dieudonne dichotomy assumes a field, a nonzero
common quadratic value, and `2 ≠ 0`.
The determinant's square needs a separating polar form on a finite free module over a domain, and
its range and index a nondegenerate form on a nonzero finite-dimensional space over a field in
which `2 ≠ 0`.
The endomorphism characterization needs a separating polar form on a finite free module over a
domain.

* J.-P. Serre, *A Course in Arithmetic* (1973), Chapter IV.
* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry* (1989), Chapter I §2.
* E. Artin, *Geometric Algebra* (1957), Chapter III.
* O. T. O'Meara, *Introduction to Quadratic Forms* (1963), §43.
  The endomorphism characterization below is the algebraic observation in this section.
-/

public section

open QuadraticMap
open scoped Matrix

universe u v w

namespace TauCeti

namespace QuadraticMap

section CommSemiring

variable {R : Type u} {M : Type v} {N : Type w} [CommSemiring R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- The orthogonal group of a quadratic map: the linear automorphisms of `M` that preserve `Q`.

Mathlib's `Matrix.orthogonalGroup n R` is a coordinate version of this for the standard form on
`n → R`: its matrices preserve `x ↦ ∑ i, x i ^ 2`, and are all of its isometries as soon as `2` is
not a zero divisor in `R`. `QuadraticMap.IsometryEquiv Q Q` is the same underlying set as
`orthogonalGroup Q` (see `orthogonalGroupEquivIsometryEquiv`) but carries no group structure. -/
def orthogonalGroup (Q : QuadraticMap R M N) : Subgroup (M ≃ₗ[R] M) where
  carrier := {f | ∀ m, Q (f m) = Q m}
  one_mem' _ := rfl
  mul_mem' hf hg m := (hf _).trans (hg m)
  inv_mem' {f} hf m := by
    have h := hf (f.symm m)
    rwa [f.apply_symm_apply, eq_comm] at h

variable {Q : QuadraticMap R M N}

@[simp]
theorem mem_orthogonalGroup_iff {f : M ≃ₗ[R] M} :
    f ∈ orthogonalGroup Q ↔ ∀ m, Q (f m) = Q m := Iff.rfl

/-- The defining property of an orthogonal automorphism, in the form in which it rewrites.

This is deliberately not a `simp` lemma: its left-hand side `Q (f m)` matches every application
of every quadratic map to every linear equivalence, and discharging the side goal
`f ∈ orthogonalGroup Q` unfolds through `mem_orthogonalGroup_iff` to `∀ m, Q (f m) = Q m`, which
this lemma applies to again. Name it explicitly in the `simp` calls that want it. -/
theorem map_app_of_mem_orthogonalGroup {f : M ≃ₗ[R] M} (hf : f ∈ orthogonalGroup Q) (m : M) :
    Q (f m) = Q m := hf m

/-- The orthogonal group of `Q`, as a set, is Mathlib's type of self-isometries of `Q`. The content
of `orthogonalGroup` is the group structure, which `QuadraticMap.IsometryEquiv` does not carry. -/
def orthogonalGroupEquivIsometryEquiv (Q : QuadraticMap R M N) :
    orthogonalGroup Q ≃ Q.IsometryEquiv Q where
  toFun f := { (f : M ≃ₗ[R] M) with map_app' := mem_orthogonalGroup_iff.mp f.property }
  invFun e := ⟨(e : M ≃ₗ[R] M), mem_orthogonalGroup_iff.mpr e.map_app⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem coe_orthogonalGroupEquivIsometryEquiv (Q : QuadraticMap R M N) (f : orthogonalGroup Q) :
    ⇑(orthogonalGroupEquivIsometryEquiv Q f) = ⇑(f : M ≃ₗ[R] M) := by
  simp only [orthogonalGroupEquivIsometryEquiv]
  rfl

end CommSemiring

end QuadraticMap

end TauCeti

namespace QuadraticMap.IsometryEquiv

section Congr

variable {R : Type u} {M₁ : Type*} {M₂ : Type*} {M₃ : Type*} {N : Type w}
  [CommSemiring R]
  [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
  [AddCommMonoid M₃] [Module R M₃] [AddCommMonoid N] [Module R N]
  {Q₁ : QuadraticMap R M₁ N} {Q₂ : QuadraticMap R M₂ N}
  {Q₃ : QuadraticMap R M₃ N}

open TauCeti.QuadraticMap (orthogonalGroup mem_orthogonalGroup_iff)

end Congr

end QuadraticMap.IsometryEquiv

namespace TauCeti

namespace QuadraticMap

section Polar

variable {R : Type u} {M : Type v} {N : Type w} [CommSemiring R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {Q : QuadraticMap R M N}


/-- An orthogonal automorphism preserves the polarization of `Q`, because the polarization is
built from `Q` and the additive structure alone. -/
@[simp]
theorem polar_apply_of_mem_orthogonalGroup {f : M ≃ₗ[R] M} (hf : f ∈ orthogonalGroup Q) (x y : M) :
    polar Q (f x) (f y) = polar Q x y := by
  simp only [QuadraticMap.polar, ← map_add, map_app_of_mem_orthogonalGroup hf]

/-- As soon as `2` acts injectively on the target, preserving the polarization is the same as
preserving the quadratic map: an automorphism is orthogonal exactly when it is an isometry of the
polar bilinear form.

Only injectivity is needed, not invertibility of `2`, so this covers integral forms as well: over
`ℤ`, or more generally whenever `N` is `2`-torsion-free, `2` is not a unit but the polarization
still determines `Q`. When `2` is invertible in `R` the hypothesis is
`(isUnit_of_invertible (2 : R)).isSMulRegular N`. Some such hypothesis is needed: in characteristic
two the polarization forgets `Q` entirely on the diagonal. -/
theorem mem_orthogonalGroup_iff_polar (h2 : IsSMulRegular N (2 : R)) {f : M ≃ₗ[R] M} :
    f ∈ orthogonalGroup Q ↔ ∀ x y, polar Q (f x) (f y) = polar Q x y := by
  refine ⟨polar_apply_of_mem_orthogonalGroup, fun h m => ?_⟩
  -- Mathlib's `polar_self` is stated over a `CommRing`; the diagonal identity itself needs only
  -- `QuadraticMap.map_add_self`, which holds over a `CommSemiring`.
  have key : ∀ x : M, (2 : R) • Q x = polar Q x x := fun x => by
    rw [two_smul]
    simp only [QuadraticMap.polar, QuadraticMap.map_add_self]
    abel
  exact h2 ((key (f m)).trans ((h m m).trans (key m).symm))

end Polar

section PolarBilin

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]

/-- The orthogonal group of a quadratic form is the isometry group of its polar bilinear form, as
soon as `2` is a regular scalar: `orthogonalGroup Q` and `LinearMap.isometryGroup
Q.polarBilin` are then two names for the same subgroup of `M ≃ₗ[R] M`, and the bilinear-form API —
the Gram-matrix criterion, `det ^ 2 = 1`, base change — applies to `O(Q)` through it. Some such
hypothesis is needed: in characteristic two the polarization forgets `Q` on the diagonal. -/
theorem orthogonalGroup_eq_isometryGroup_polarBilin (h2 : IsSMulRegular R (2 : R))
    (Q : QuadraticForm R M) :
    orthogonalGroup Q = LinearMap.isometryGroup Q.polarBilin := by
  ext f
  simp only [mem_orthogonalGroup_iff_polar h2, LinearMap.mem_isometryGroup_iff,
    QuadraticMap.polarBilin_apply_apply]

end PolarBilin

section Det

variable {R : Type u} {M : Type v} {N : Type w} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommMonoid N] [Module R N]

/-- The special orthogonal group: the orthogonal automorphisms of determinant one.

The determinant is Mathlib's `LinearEquiv.det`, which is `1` by convention on a module that is not
finite free; on such a module this subgroup is therefore all of `orthogonalGroup Q`. -/
noncomputable def specialOrthogonalGroup (Q : QuadraticMap R M N) :
    Subgroup (M ≃ₗ[R] M) :=
  orthogonalGroup Q ⊓ (LinearEquiv.det (R := R) (M := M)).ker

variable {Q : QuadraticMap R M N}

@[simp]
theorem mem_specialOrthogonalGroup_iff {f : M ≃ₗ[R] M} :
    f ∈ specialOrthogonalGroup Q ↔ f ∈ orthogonalGroup Q ∧ LinearEquiv.det f = 1 := Iff.rfl

section PolarBilin

variable (Q : QuadraticForm R M)

/-- When multiplication by two is injective, the special orthogonal group of a quadratic form is
the determinant-one isometry group of its polar bilinear form. This is the determinant-one
counterpart of `orthogonalGroup_eq_isometryGroup_polarBilin`. -/
theorem specialOrthogonalGroup_eq_specialIsometryGroup_polarBilin
    (h2 : IsSMulRegular R (2 : R)) :
    specialOrthogonalGroup Q = LinearMap.BilinForm.specialIsometryGroup Q.polarBilin := by
  ext g
  rw [mem_specialOrthogonalGroup_iff, LinearMap.BilinForm.mem_specialIsometryGroup_iff,
    orthogonalGroup_eq_isometryGroup_polarBilin h2]

/-- The canonical group isomorphism between `SO(Q)` and the determinant-one isometry group of the
polar bilinear form. -/
noncomputable def specialOrthogonalGroupEquivSpecialIsometryGroupPolarBilin
    (h2 : IsSMulRegular R (2 : R)) :
    specialOrthogonalGroup Q ≃* LinearMap.BilinForm.specialIsometryGroup Q.polarBilin :=
  MulEquiv.subgroupCongr (specialOrthogonalGroup_eq_specialIsometryGroup_polarBilin Q h2)

end PolarBilin

end Det

end QuadraticMap

end TauCeti

namespace QuadraticMap

section Neg

variable {R : Type u} {M : Type v} {N : Type w} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommMonoid N] [Module R N] (Q : QuadraticMap R M N)

end Neg

section Det

variable {R : Type u} {M : Type v} {N : Type w} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommMonoid N] [Module R N]

variable {Q : QuadraticMap R M N}

end Det

end QuadraticMap

namespace QuadraticMap.IsometryEquiv

section SpecialCongr

variable {R : Type u} {M₁ : Type*} {M₂ : Type*} {M₃ : Type*} {N : Type w} [CommRing R]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
  [AddCommGroup M₃] [Module R M₃] [AddCommMonoid N] [Module R N]
  {Q₁ : QuadraticMap R M₁ N} {Q₂ : QuadraticMap R M₂ N}
  {Q₃ : QuadraticMap R M₃ N}

open TauCeti.QuadraticMap (orthogonalGroup specialOrthogonalGroup)

end SpecialCongr

end QuadraticMap.IsometryEquiv

namespace QuadraticMap

open TauCeti.QuadraticMap (orthogonalGroup specialOrthogonalGroup)

section Coordinate

variable {R : Type u} [CommSemiring R] {n : Type v} [Fintype n] [DecidableEq n]
  {N : Type w} [AddCommMonoid N] [Module R N]

end Coordinate

section SpecialCoordinate

variable {R : Type u} [CommRing R] {n : Type v} [Fintype n] [DecidableEq n]
  {N : Type w} [AddCommMonoid N] [Module R N]

end SpecialCoordinate

end QuadraticMap

namespace TauCeti

namespace QuadraticMap

section Reflection

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) (v : M) [Invertible (Q v)]

/-- The linear functional `y ↦ polar Q v y / Q v`, whose kernel the reflection in `v` fixes. It is
normalized so that it takes the value `2` at `v`, which is Mathlib's convention for
`Module.reflection`. -/
private def reflectionDual : Module.Dual R M := ⅟(Q v) • Q.polarBilin v

private theorem reflectionDual_apply (y : M) :
    reflectionDual Q v y = ⅟(Q v) * polar Q v y := by
  simp [reflectionDual]

private theorem reflectionDual_apply_self : reflectionDual Q v v = 2 := by
  rw [reflectionDual_apply, polar_self, two_nsmul, ← two_mul, ← mul_assoc, mul_right_comm,
    invOf_mul_self, one_mul]

/-- The reflection in a vector `v` of invertible norm: `y ↦ y - (polar Q v y / Q v) • v`. This is
Mathlib's `Module.reflection` for the functional `y ↦ polar Q v y / Q v`. When `2` is invertible it
is the reflection in the hyperplane `v ^ ⊥`. In characteristic two `v` lies in the kernel of
`polar Q v` and the map fixes `v`; over a field it is then a transvection, or the identity when
`polar Q v = 0`. -/
noncomputable def reflection : M ≃ₗ[R] M :=
  Module.reflection (reflectionDual_apply_self Q v)

theorem reflection_apply (y : M) :
    reflection Q v y = y - (⅟(Q v) * polar Q v y) • v := by
  rw [reflection, Module.reflection_apply, reflectionDual_apply]

@[simp]
theorem reflection_apply_self : reflection Q v v = -v :=
  Module.reflection_apply_self _

/-- **Reflections are orthogonal.** These are the generators a Cartan-Dieudonné theorem writes an
orthogonal automorphism as a product of, over a field of characteristic not two, for a nondegenerate
form, in finite dimension; none of that is assumed here. In characteristic two `polar Q v v` is
`2 • Q v = 0`, so `v` lies in the kernel of `polar Q v` and `reflection Q v` fixes `v` (over a
field it is a transvection or the identity), which is why that theorem excludes characteristic
two. They are also the image of the
generating vectors of the Pin group under twisted conjugation. -/
theorem reflection_mem_orthogonalGroup : reflection Q v ∈ orthogonalGroup Q := by
  intro y
  rw [reflection_apply]
  set c : R := ⅟(Q v) * polar Q v y with hc
  have hcv : c * Q v = polar Q v y := by
    rw [hc, mul_comm (⅟(Q v)) (polar Q v y), mul_assoc, invOf_mul_self, mul_one]
  have hexp : Q (y - c • v) = Q y + c * (c * Q v) - c * polar Q v y := by
    rw [sub_eq_add_neg, QuadraticMap.map_add ⇑Q, QuadraticMap.map_neg, QuadraticMap.map_smul,
      polar_neg_right, polar_smul_right, QuadraticMap.polar_comm ⇑Q y v, smul_eq_mul, smul_eq_mul]
    ring
  rw [hexp, hcv, add_sub_cancel_right]

/-- The reflection in a vector of invertible norm, as an element of the orthogonal group.

`reflection_mem_orthogonalGroup` gives the membership; this bundles it, so that statements about
reflections inside `orthogonalGroup Q` — products of reflections, membership in the range of the
Pin and Spin actions, generation results — can name the group element instead of repeating the
anonymous constructor. -/
noncomputable def reflectionOrthogonal : orthogonalGroup Q :=
  ⟨reflection Q v, reflection_mem_orthogonalGroup Q v⟩

@[simp]
theorem coe_reflectionOrthogonal :
    (reflectionOrthogonal Q v : M ≃ₗ[R] M) = reflection Q v := by
  simp only [reflectionOrthogonal]

end Reflection

end QuadraticMap

end TauCeti

namespace QuadraticMap

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
  (Q : QuadraticForm R M) (v : M) [Invertible (Q v)]

open TauCeti.QuadraticMap (reflectionOrthogonal coe_reflectionOrthogonal)

end QuadraticMap

namespace TauCeti

namespace QuadraticMap

section ReflectionMap

variable {R : Type u} {M : Type v} {M₁ : Type*} {M₂ : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
  {Q₁ : QuadraticForm R M₁} {Q₂ : QuadraticForm R M₂}

end ReflectionMap

section ReflectionField

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V)

end ReflectionField

end QuadraticMap

end TauCeti

namespace QuadraticForm

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V)

end QuadraticForm

namespace TauCeti

namespace QuadraticMap

section ReflectionField

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V)

end ReflectionField

section CartanDieudonneStep

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M)

/-- If `x` and `y` have the same quadratic value, reflecting `x` in `x - y` carries it to `y`
whenever `x - y` has invertible norm. -/
theorem reflection_sub_apply_eq_of_map_eq (x y : M) (hxy : Q x = Q y)
    [Invertible (Q (x - y))] :
    reflection Q (x - y) x = y := by
  rw [reflection_apply]
  have hpolar : polar Q (x - y) x = Q (x - y) := by
    calc
      _ = (2 : R) * Q x - polar Q y x := by
        rw [polar_sub_left, polar_self]
        ring
      _ = Q (x - y) := by
        conv_rhs =>
          rw [sub_eq_add_neg, QuadraticMap.map_add ⇑Q, QuadraticMap.map_neg, polar_neg_right]
        rw [hxy, QuadraticMap.polar_comm ⇑Q y x]
        ring
  rw [hpolar, invOf_mul_self, one_smul, sub_sub_cancel]

/-- If `x` and `y` have the same quadratic value, reflecting `x` in `x + y` carries it to `-y`
whenever `x + y` has invertible norm. -/
theorem reflection_add_apply_eq_neg_of_map_eq (x y : M) (hxy : Q x = Q y)
    [Invertible (Q (x + y))] :
    reflection Q (x + y) x = -y := by
  have key : ∀ (z : M) (_ : Invertible (Q z)), z = x - -y → reflection Q z x = -y := by
    rintro z _ rfl
    exact reflection_sub_apply_eq_of_map_eq Q x (-y) (hxy.trans (Q.map_neg y).symm)
  exact key _ _ (sub_neg_eq_add x y).symm

section Field

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V) [NeZero (2 : K)]

/-- If `x` and `y` have the same nonzero quadratic value, at least one of `x - y` and `x + y`
has nonzero, hence invertible, norm. -/
theorem isUnit_sub_or_add_of_map_eq (x y : V) (hxy : Q x = Q y) (hy : Q y ≠ 0) :
    IsUnit (Q (x - y)) ∨ IsUnit (Q (x + y)) := by
  rw [isUnit_iff_ne_zero, isUnit_iff_ne_zero]
  by_cases hsub : Q (x - y) = 0
  · right
    intro hadd
    have hsum : Q (x - y) + Q (x + y) = 4 * Q y := by
      rw [sub_eq_add_neg, QuadraticMap.map_add ⇑Q, QuadraticMap.map_neg, polar_neg_right,
        QuadraticMap.map_add ⇑Q, hxy]
      ring
    have hzero : (4 : K) * Q y = 0 := by simpa [hsub, hadd] using hsum.symm
    have h4 : (4 : K) ≠ 0 := by
      simpa only [show (4 : K) = 2 * 2 by norm_num] using
        mul_ne_zero (NeZero.ne (2 : K)) (NeZero.ne (2 : K))
    exact hy ((mul_eq_zero.mp hzero).resolve_left h4)
  · exact Or.inl hsub

end Field

end CartanDieudonneStep

end QuadraticMap

end TauCeti

namespace QuadraticMap

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V) [NeZero (2 : K)]

open TauCeti.QuadraticMap (isUnit_sub_or_add_of_map_eq orthogonalGroupEquivIsometryEquiv
  reflectionOrthogonal reflection_add_apply_eq_neg_of_map_eq reflection_sub_apply_eq_of_map_eq
  reflection)

/-- A specified orthogonal transport between vectors of the same nonzero quadratic value.
It is the reflection in `x - y` when that vector is anisotropic; otherwise it is the reflection
in `x + y` followed by the reflection in `y`. In particular it uses at most two reflections,
even when the form is degenerate or the space is infinite-dimensional.

This is the explicit transitivity construction of Artin, *Geometric Algebra*, Chapter III. -/
noncomputable def reflectionTransport (x y : V) (hxy : Q x = Q y) (hy : Q y ≠ 0) :
    TauCeti.QuadraticMap.orthogonalGroup Q := by
  classical
  by_cases hsub : Q (x - y) ≠ 0
  · letI := (isUnit_iff_ne_zero.mpr hsub).invertible
    exact reflectionOrthogonal Q (x - y)
  · have hadd : IsUnit (Q (x + y)) :=
      (isUnit_sub_or_add_of_map_eq Q x y hxy hy).resolve_left
        (by simpa only [isUnit_iff_ne_zero] using hsub)
    letI := hadd.invertible
    letI := (isUnit_iff_ne_zero.mpr hy).invertible
    exact reflectionOrthogonal Q y * reflectionOrthogonal Q (x + y)

/-- The anisotropic-difference branch of the specified transport is one reflection. -/
@[simp]
theorem reflectionTransport_eq_reflection (x y : V) (hxy : Q x = Q y) (hy : Q y ≠ 0)
    [Invertible (Q (x - y))] :
    Q.reflectionTransport x y hxy hy = reflectionOrthogonal Q (x - y) := by
  simp only [reflectionTransport,
    dite_eq_left (isUnit_of_invertible (Q (x - y))).ne_zero]
  congr 1
  exact Subsingleton.elim _ _

/-- The isotropic-difference branch of the specified transport is two reflections. -/
@[simp]
theorem reflectionTransport_eq_reflection_mul_reflection (x y : V) (hxy : Q x = Q y)
    (hy : Q y ≠ 0) (hsub : Q (x - y) = 0)
    [Invertible (Q y)] [Invertible (Q (x + y))] :
    Q.reflectionTransport x y hxy hy =
      reflectionOrthogonal Q y * reflectionOrthogonal Q (x + y) := by
  simp only [reflectionTransport, dite_eq_right (not_ne_iff.mpr hsub)]
  congr 2 <;> exact Subsingleton.elim _ _

-- Branch normalization can erase the transport head before its application equation matches.
/-- The specified product of at most two reflections sends `x` to `y`. -/
@[simp↓]
theorem reflectionTransport_apply (x y : V) (hxy : Q x = Q y) (hy : Q y ≠ 0) :
    (Q.reflectionTransport x y hxy hy : V ≃ₗ[K] V) x = y := by
  by_cases hsub : Q (x - y) ≠ 0
  · let := (isUnit_iff_ne_zero.mpr hsub).invertible
    simpa using reflection_sub_apply_eq_of_map_eq Q x y hxy
  · have hadd := (isUnit_sub_or_add_of_map_eq Q x y hxy hy).resolve_left
      (by simpa only [isUnit_iff_ne_zero] using hsub)
    let := hadd.invertible
    let := (isUnit_iff_ne_zero.mpr hy).invertible
    have hneg := reflection_add_apply_eq_neg_of_map_eq Q x y hxy
    simp [reflectionTransport_eq_reflection_mul_reflection Q x y hxy hy
      (not_ne_iff.mp hsub), hneg, map_neg]

-- Match self-transport before normalizing its two-reflection branch.

/-- **Witt transitivity** (Lam I.4.5): over a field of characteristic different from two, any two
vectors with the same nonzero value are related by an isometry of the quadratic form. -/
theorem exists_isometryEquiv_apply_eq_of_map_eq {x y : V} (hxy : Q x = Q y)
    (hy : Q y ≠ 0) : ∃ f : Q.IsometryEquiv Q, f x = y := by
  exact ⟨orthogonalGroupEquivIsometryEquiv Q (Q.reflectionTransport x y hxy hy), by simp⟩

end QuadraticMap

namespace TauCeti

namespace QuadraticMap

section DetSquare

variable {R : Type u} {M : Type v} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
  [Module.Free R M] [Module.Finite R M]

end DetSquare

section DetField

variable {K : Type u} {V : Type v} [Field K] [NeZero (2 : K)] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {Q : QuadraticForm K V}

end DetField

section Endomorphism

variable {R : Type u} {M : Type v} [CommRing R] [IsDomain R] [AddCommGroup M]
  [Module R M] [Module.Free R M] [Module.Finite R M]

end Endomorphism

end QuadraticMap

end TauCeti
