/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Prod
public import TauCeti.LinearAlgebra.QuadraticForm.PosDef
public import TauCeti.RingTheory.TensorProduct.IsBaseChange
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
public import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Ring.Hom.InjSurj
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs


/-!
This file extends bilinear forms to abstract base changes through `IsBaseChange.bilinForm`,
using Mathlib's canonical tensor base change and transport along a linear equivalence. It also
records how nondegeneracy behaves under base change.

Nondegeneracy is not preserved by an arbitrary base change: a form can acquire a kernel when its
discriminant becomes a zero divisor. On a finite free module it is exactly the nonvanishing of
that discriminant, so any structure map between integral domains reflects it, and an injective one
also preserves it. The theorems
`LinearMap.BilinForm.nondegenerate_of_nondegenerate_baseChange` and
`LinearMap.BilinForm.nondegenerate_baseChange_iff`, and the computations behind them,
`LinearMap.BilinForm.toMatrix_baseChange` and `LinearMap.BilinForm.det_toMatrix_baseChange`, say
that base change acts entrywise on the Gram matrix of a basis and maps its determinant accordingly.
`IsBaseChange.nondegenerate_bilinForm_iff` transfers the latter to `IsBaseChange.bilinForm`.

When the scalar algebra is free over the original semiring, the left kernel of the base-changed
form is the base change of the left kernel, so base change preserves left separation
and nondegeneracy without any finiteness or freeness hypothesis on the module carrying the form.
In particular, this applies to arbitrary extensions of fields, even in infinite dimension.
Injective localizations also preserve separation and nondegeneracy without any condition on the
module carrying the form.

Over an ordered field, base change into a linearly ordered commutative ring along an
order-preserving structure map also preserves and reflects positive definiteness of the quadratic
map associated to a bilinear form on a finite-dimensional space; this is how a rational form is
compared with its real extension.

* `IsBaseChange.bilinForm`: extension to an abstract base change, characterized by its values
  on the original module.
* `IsBaseChange.bilinForm_tmul`: extension commutes with tensor products of bilinear forms.
* `LinearMap.BilinForm.baseChange_rTensor_rTensor`: the canonical base change is natural along
  algebra maps of the scalars.
* `LinearMap.BilinForm.ker_baseChange`: the left kernel of a bilinear form commutes with a free
  scalar extension.
* `LinearMap.SeparatingLeft.baseChange`: a free scalar extension preserves left separation.
* `LinearMap.BilinForm.Nondegenerate.baseChange`: a free scalar extension preserves
  nondegeneracy, without a finite-dimensionality assumption.
* `LinearMap.BilinForm.Nondegenerate.baseChange_of_isLocalization`: an injective localization
  preserves nondegeneracy, without a freeness or finiteness assumption on the module.
* `LinearMap.BilinForm.baseChange_smul`, `LinearMap.BilinForm.baseChange_add`,
  `LinearMap.BilinForm.baseChange_neg`, `LinearMap.BilinForm.baseChange_sub`: scalar extension
  commutes with scalar multiplication, addition, negation and subtraction of forms.
* `LinearMap.BilinForm.baseChange_compl₁₂`: scalar extension commutes with composing a form with
  linear maps on both sides.
* `LinearMap.BilinForm.compl₁₂_baseChange_eq_smul`: a similitude `B.compl₁₂ f f = c • B`
  base-changes to a similitude of `B.baseChange A` with multiplier `algebraMap R A c`.
* `LinearMap.BilinForm.IsAlt.baseChange`: scalar extension preserves alternating forms, using
  `LinearMap.BilinForm.IsSymm.tmul_isAlt` with the algebra's multiplication form.
* `LinearMap.BilinForm.liftBaseChange`: lifting a form-preserving map preserves the
  base-changed form, without assuming the map exhibits a base change.
* `IsBaseChange.bilinForm_baseChange`: if a bilinear form restricts along a map to a
  second form, evaluating it through the associated base-change equivalence agrees with the
  canonical base change of the second form.
* `IsBaseChange.bilinFormIsometryEquiv`: in that situation the base-change equivalence is an
  isometric equivalence from the canonical base change of the second form.
* `LinearMap.BilinForm.baseChange_baseChange_baseChange`: base-changed maps preserving a bilinear
  form preserve its base change.
* `LinearMap.BilinForm.toMatrix_baseChange`: the Gram matrix of a base-changed form, in the
  base-changed basis, is the entrywise image of the original Gram matrix.
* `LinearMap.BilinForm.det_toMatrix_baseChange`: the determinant of that Gram matrix is the image of
  the original determinant.
* `LinearMap.BilinForm.nondegenerate_of_nondegenerate_baseChange`: a bilinear form on a finite free
  module over an integral domain is nondegenerate as soon as its base change into a second integral
  domain is, with no hypothesis on the structure map.
* `LinearMap.BilinForm.nondegenerate_baseChange_iff`: along an injective structure map between
  integral domains the implication is an equivalence.
* `IsBaseChange.nondegenerate_bilinForm_iff`: the same equivalence for `IsBaseChange.bilinForm`.
* `LinearMap.BilinForm.IsometryEquiv.baseChange`: an isometric equivalence of bilinear forms
  base-changes to an isometric equivalence of their base changes.
* `TauCeti.bilinFormBaseChangeProdIsometry`: base change commutes with products of
  bilinear forms, via the canonical tensor-product equivalence.
* `LinearMap.BilinForm.posDef_toQuadraticMap_baseChange_iff`: along an order-preserving
  structure map from an ordered field to a linearly ordered commutative ring, base change preserves
  and reflects positive definiteness of the quadratic map of any finite-dimensional bilinear form.
-/

public section

open Module TensorProduct

namespace LinearMap.BilinForm

section Preservation

variable {R A M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M]

/-- Scalar extension commutes with flipping a bilinear form. -/
@[simp]
theorem baseChange_flip (B : LinearMap.BilinForm R M) :
    B.flip.baseChange A = (B.baseChange A).flip := by
  ext x y
  simp

variable (A) in
/-- **The kernel of a bilinear form commutes with free scalar extension.** The left kernel of the
base change of `B` to a free `R`-algebra `A` is the base change of the left kernel of `B`, with no
finiteness assumption on the module carrying the form. In particular this holds for every
extension of fields, even in infinite dimension. -/
theorem ker_baseChange [Module.Free R A] (B : LinearMap.BilinForm R M) :
    LinearMap.ker (B.baseChange A) = (LinearMap.ker B).baseChange A := by
  classical
  refine le_antisymm (fun x hx => ?_) (Submodule.baseChange_le_iff_le_comap.2 fun m hm => ?_)
  · let b := Module.Free.chooseBasis R A
    let e := TensorProduct.equivFinsuppOfBasisLeft (N := M) b
    -- Evaluating the extended form and then taking a scalar coordinate is the same as evaluating
    -- the original form on the corresponding tensor coordinate.
    have hcoord (z : A ⊗[R] M) (i) (w : M) :
        B (e z i) w = b.repr (B.baseChange A z (1 ⊗ₜ[R] w)) i := by
      induction z with
      | tmul a m => simp [e, mul_comm]
      | add z z' hz hz' => simp [hz, hz']
    have hmem (i) : e x i ∈ LinearMap.ker B :=
      LinearMap.ext fun w => by simpa [LinearMap.mem_ker.1 hx] using hcoord x i w
    rw [← e.symm_apply_apply x, TensorProduct.equivFinsuppOfBasisLeft_symm_apply]
    exact Submodule.finsuppSum_mem _ _ _ _ fun i _ =>
      Submodule.tmul_mem_baseChange_of_mem _ (hmem i)
  · rw [Submodule.mem_comap, Submodule.restrictScalars_mem, LinearMap.mem_ker]
    ext y
    simp [LinearMap.mem_ker.1 hm]

variable (A) in
/-- A free scalar extension preserves left separation of a bilinear form, with no finiteness
assumption on the module carrying the form. -/
theorem _root_.LinearMap.SeparatingLeft.baseChange [Module.Free R A]
    {B : LinearMap.BilinForm R M} (hB : B.SeparatingLeft) :
    (B.baseChange A).SeparatingLeft := by
  rw [LinearMap.separatingLeft_iff_ker_eq_bot] at hB ⊢
  rw [ker_baseChange, hB, Submodule.baseChange_bot]

variable (A) in
/-- A free scalar extension preserves right separation of a bilinear form, with no finiteness
assumption on the module carrying the form. -/
theorem _root_.LinearMap.SeparatingRight.baseChange [Module.Free R A]
    {B : LinearMap.BilinForm R M} (hB : B.SeparatingRight) :
    (B.baseChange A).SeparatingRight := by
  have h := LinearMap.SeparatingLeft.baseChange A (B := B.flip) hB
  rw [baseChange_flip] at h
  exact h

variable (A) in
/-- A free scalar extension preserves nondegeneracy of a bilinear form, with no finiteness
assumption on the module carrying the form. In particular, this applies to extensions of fields. -/
theorem Nondegenerate.baseChange [Module.Free R A] {B : LinearMap.BilinForm R M}
    (hB : B.Nondegenerate) : (B.baseChange A).Nondegenerate :=
  ⟨hB.1.baseChange A, hB.2.baseChange A⟩

end Preservation

section Arithmetic

variable {R A M : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M]

/-- Scalar extension commutes with addition of bilinear forms. -/
@[simp]
theorem baseChange_add (B B' : LinearMap.BilinForm R M) :
    (B + B').baseChange A = B.baseChange A + B'.baseChange A := by
  ext a x
  simp [add_smul]

end Arithmetic

section Ring

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommMonoid M] [Module R M]

end Ring

end LinearMap.BilinForm

namespace IsBaseChange

section BilinForm

variable {R A M N : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [Module A N]
  [IsScalarTower R A N] {f : M →ₗ[R] N}

end BilinForm

end IsBaseChange

namespace TauCeti

section

variable {R : Type*} {A : Type*} {M : Type*} {N : Type*}
variable [CommSemiring R] [CommSemiring A] [Algebra R A]
variable [AddCommMonoid M] [Module R M]
variable [AddCommMonoid N] [Module A N] [Module R N] [IsScalarTower R A N]
variable {f : M →ₗ[R] N}


/-- If `B` restricts along `f` to `B'`, evaluating `B` on the images of `f.liftBaseChange A`
agrees with the canonical base change of `B'`. The map `f` need not exhibit a base change. -/
theorem _root_.LinearMap.BilinForm.liftBaseChange (B' : LinearMap.BilinForm R M)
    (B : LinearMap.BilinForm A N)
    (hB : ∀ x y : M, B (f x) (f y) = algebraMap R A (B' x y)) (x y : A ⊗[R] M) :
    B (f.liftBaseChange A x) (f.liftBaseChange A y) = B'.baseChange A x y := by
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [map_add, LinearMap.add_apply, hx₁, hx₂]
  | tmul a m =>
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ hy₁ hy₂ =>
      simp only [map_add, hy₁, hy₂]
    | tmul a' m' =>
      simp only [LinearMap.liftBaseChange_tmul, LinearMap.BilinForm.smul_left,
        LinearMap.BilinForm.smul_right, LinearMap.BilinForm.baseChange_tmul,
        hB, Algebra.smul_def]
      ring

/-- If `B` restricts along a base-change map to `B'`, its base-change equivalence preserves
the canonical base change of `B'`. -/
theorem _root_.IsBaseChange.bilinForm_baseChange (h : IsBaseChange A f)
    (B' : LinearMap.BilinForm R M) (B : LinearMap.BilinForm A N)
    (hB : ∀ x y : M, B (f x) (f y) = algebraMap R A (B' x y)) (x y : A ⊗[R] M) :
    B (h.equiv x) (h.equiv y) = B'.baseChange A x y := by
  have hf : f.liftBaseChange A = h.equiv.toLinearMap := by
    ext
    simp [IsBaseChange.equiv_tmul]
  simpa only [hf, LinearEquiv.coe_coe] using B'.liftBaseChange B hB x y

end

end TauCeti

namespace LinearMap.BilinForm

section Semiring

variable {R A M ι : Type*}
variable [CommSemiring R] [CommSemiring A] [Algebra R A]
variable [AddCommMonoid M] [Module R M]

end Semiring

section Nondegenerate

variable {R A M ι : Type*}
variable [CommRing R] [CommRing A] [Algebra R A]
variable [AddCommGroup M] [Module R M]

end Nondegenerate

end LinearMap.BilinForm

namespace IsBaseChange

section Nondegenerate

variable {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [AddCommMonoid N] [Module R N] [Module A N]
  [IsScalarTower R A N] {f : M →ₗ[R] N}

end Nondegenerate

end IsBaseChange

namespace TauCeti

section IsometryEquiv

variable {R A M₁ M₂ : Type*}
variable [CommSemiring R] [CommSemiring A] [Algebra R A]
variable [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
variable {B₁ : LinearMap.BilinForm R M₁} {B₂ : LinearMap.BilinForm R M₂}

end IsometryEquiv

end TauCeti

namespace LinearMap.BilinForm

section PosDef

variable {F K V : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] [Algebra F K] [SMulPosStrictMono F K]
  [AddCommGroup V] [Module F V] [FiniteDimensional F V]

private theorem posDef_toQuadraticMap_baseChange_of_isSymm {B : LinearMap.BilinForm F V}
    (hB : B.IsSymm) (h : B.toQuadraticMap.PosDef) : (B.baseChange K).toQuadraticMap.PosDef := by
  let _ : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  let _ : Invertible (2 : K) := (Invertible.map (algebraMap F K) 2).copy 2 (map_ofNat _ _).symm
  -- An orthogonal basis `v` base-changes to an orthogonal basis `w` of `B.baseChange K`, whose
  -- diagonal values are the images of the positive diagonal values of `B`.
  obtain ⟨v, hv⟩ := exists_orthogonal_basis (isSymm_iff.mp hB)
  set w := v.baseChange K
  have hassoc : QuadraticMap.associated (R := K) (B.baseChange K).toQuadraticMap = B.baseChange K :=
    QuadraticMap.associated_left_inverse K (IsSymm.baseChange K (isSymm_iff.mp hB)).eq
  have hw (i j) : B.baseChange K (w i) (w j) = algebraMap F K (B (v i) (v j)) := by
    simp [w, Basis.baseChange_apply, baseChange_tmul, Algebra.algebraMap_eq_smul_one]
  have hortho : (QuadraticMap.associated (R := K) (B.baseChange K).toQuadraticMap).IsOrthoᵢ w := by
    intro i j hij
    simp only [Function.onFun, hassoc, hw, hv hij, map_zero]
  have hpos (i) : 0 < (B.baseChange K).toQuadraticMap (w i) := by
    rw [LinearMap.BilinMap.toQuadraticMap_apply, hw]
    exact algebraMap_pos K (h _ (v.ne_zero i))
  have hQ : (B.baseChange K).toQuadraticMap =
      ((B.baseChange K).toQuadraticMap.basisRepr w).comp w.equivFun.toLinearMap := by
    ext z
    simp [QuadraticMap.basisRepr]
  rw [hQ, QuadraticMap.basisRepr_eq_of_iIsOrtho _ w hortho]
  exact ((QuadraticMap.posDef_weightedSumSquares_iff _).mpr hpos).comp _ w.equivFun.injective

/-- **Positive definiteness is preserved and reflected by an ordered scalar extension.** For a
bilinear form on a finite-dimensional space over an ordered field `F`, and a linearly ordered
commutative ring `K` whose structure map from `F` is strictly monotone, the quadratic map of the
base change of `B` to `K` is positive definite exactly when that of `B` is. No symmetry assumption
is needed. In particular a rational form is positive definite exactly when its real extension is. -/
theorem posDef_toQuadraticMap_baseChange_iff (B : LinearMap.BilinForm F V) :
    (B.baseChange K).toQuadraticMap.PosDef ↔ B.toQuadraticMap.PosDef := by
  wlog hB : B.IsSymm generalizing B
  · -- Symmetrization doubles every diagonal value, before and after base change.
    have hsym : (B + B.flip).IsSymm := by
      constructor
      intro x y
      simp [add_comm]
    have hbase : (B + B.flip).baseChange K = B.baseChange K + (B.baseChange K).flip := by
      rw [baseChange_add, baseChange_flip]
    simpa only [hbase, posDef_toQuadraticMap_add_flip_iff] using this (B + B.flip) hsym
  constructor
  · -- Reflection: evaluate on the nonzero vector `1 ⊗ x`.
    intro h x hx
    have h1 : (1 : K) ⊗ₜ[F] x ≠ 0 :=
      fun h0 ↦ hx ((Module.FaithfullyFlat.one_tmul_eq_zero_iff F V x).mp h0)
    have := h _ h1
    rw [LinearMap.BilinMap.toQuadraticMap_apply, baseChange_tmul, one_mul] at this
    rw [LinearMap.BilinMap.toQuadraticMap_apply]
    exact (smul_pos_iff_of_pos_right zero_lt_one).mp this
  · exact posDef_toQuadraticMap_baseChange_of_isSymm hB

end PosDef

end LinearMap.BilinForm
