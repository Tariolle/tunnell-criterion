/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Prod
public import TauCeti.LinearAlgebra.IntegralLattice.Even
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Orientation
public import Mathlib.LinearAlgebra.SpecialLinearGroup
public import Mathlib.RingTheory.QuotSMulTop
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
public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Signature
public import TauCeti.LinearAlgebra.BilinearForm.Isometry
public import Backport.Patch.Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Endomorphism
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.Rank
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic


/-!
The orthogonal sum has product carrier and block-diagonal form, the product
`LinearMap.BilinForm.prod` of the two ambient forms. This file constructs the lattice,
its canonical carrier maps and product bases, and proves several invariant laws: rank is additive,
Gram matrices are block diagonal, determinant and discriminant are multiplicative, and evenness
and nondegeneracy are componentwise. Orthogonal sums are functorial under lattice isometries and
are associative and commutative up to canonical lattice isometry, and the product of the isometry
groups `O(L) × O(M)` embeds in `O(L ⊕ M)`, acting componentwise. This embedding need not be onto:
when the ambient space of `L` is nonzero, the factor swap of `L ⊕ L` is a self-isometry of `L ⊕ L`
outside the range of `O(L) × O(L) → O(L ⊕ L)`. The radical is the product of the component
radicals, and the signature is componentwise additive.

* `TauCeti.IntegralLattice.orthogonalSum`: the orthogonal sum lattice.
* `TauCeti.IntegralLattice.orthogonalSumCarrierEquiv`: the carrier-product equivalence.
* `TauCeti.IntegralLattice.orthogonalSumInl`, `TauCeti.IntegralLattice.orthogonalSumInr`: the
  canonical inclusions of the summands.
* `TauCeti.IntegralLattice.orthogonalSumFst`, `TauCeti.IntegralLattice.orthogonalSumSnd`: the
  canonical projections onto the summands.
* `TauCeti.IntegralLattice.orthogonalSumBasis`: the product of two carrier bases.
* `TauCeti.IntegralLattice.orthogonalSumCarrierIsometry`: the carrier-product equivalence as an
  isometry of integral forms.
* `TauCeti.IntegralLattice.Isometry.orthogonalSum`: the product of two lattice isometries.
* `TauCeti.IntegralLattice.Isometry.orthogonalSumComm`: the canonical commutativity isometry.
* `TauCeti.IntegralLattice.Isometry.orthogonalSumAssoc`: the canonical associativity isometry.
* `TauCeti.IntegralLattice.Isometry.orthogonalSumHom`: the embedding `O(L) × O(M) →* O(L ⊕ M)`.

* `TauCeti.IntegralLattice.isEven_orthogonalSum_iff`,
  `TauCeti.IntegralLattice.nondegenerate_orthogonalSum_iff`: evenness and nondegeneracy of an
  orthogonal sum are componentwise.
* `TauCeti.IntegralLattice.radical_orthogonalSum`: the radical is the product of the radicals.
* `TauCeti.IntegralLattice.signature_orthogonalSum`: signature is additive componentwise.
* `TauCeti.IntegralLattice.Isometry.orthogonalSumHom_injective`: `O(L) × O(M)` embeds in
  `O(L ⊕ M)`.

* W. Ebeling, *Lattices and Codes*, Chapter 1.
* The isometry constructions follow Mathlib's `QuadraticMap.IsometryEquiv.prod` and `prodComm` in
  `Mathlib/LinearAlgebra/QuadraticForm/Prod.lean`.
-/

public section

open Module

namespace TauCeti.IntegralLattice

universe u v w x y z

variable {V : Type u} {W : Type v}
variable [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

/-- The orthogonal sum of two integral lattices: the product carrier with the block-diagonal
product form. -/
def orthogonalSum (L : IntegralLattice V) (M : IntegralLattice W) : IntegralLattice (V × W) where
  carrier := L.carrier.prod M.carrier
  form := L.form.prod M.form
  isFullLattice := inferInstance
  isSymm := LinearMap.BilinForm.isSymm_prod_iff.mpr ⟨L.isSymm, M.isSymm⟩
  le_dual := by
    intro p hp
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro q hq
    rw [LinearMap.BilinForm.prod_apply]
    exact Submodule.add_mem _ (L.le_dual hp.1 q.1 hq.1) (M.le_dual hp.2 q.2 hq.2)

/-- The carrier of an orthogonal sum is the product of the carriers. -/
@[simp]
theorem orthogonalSum_carrier (L : IntegralLattice V) (M : IntegralLattice W) :
    (L.orthogonalSum M).carrier = L.carrier.prod M.carrier :=
  (rfl)

/-- The form of an orthogonal sum is the product of the two forms. -/
@[simp]
theorem orthogonalSum_form (L : IntegralLattice V) (M : IntegralLattice W) :
    (L.orthogonalSum M).form = L.form.prod M.form :=
  (rfl)

/-- The carrier of an orthogonal sum is canonically the product of the carrier types. -/
def orthogonalSumCarrierEquiv (L : IntegralLattice V) (M : IntegralLattice W) :
    L.orthogonalSum M ≃ₗ[ℤ] L × M :=
  (LinearEquiv.ofEq _ _ (L.orthogonalSum_carrier M)).trans
    (Submodule.prodEquiv L.carrier M.carrier)

/-- The canonical inclusion of the first carrier into an orthogonal sum. -/
def orthogonalSumInl (L : IntegralLattice V) (M : IntegralLattice W) :
    L →ₗ[ℤ] L.orthogonalSum M where
  toFun a := ⟨(a, 0), Submodule.mem_prod.mpr ⟨a.property, M.carrier.zero_mem⟩⟩
  map_add' := by intro a b; apply Subtype.ext; ext <;> simp
  map_smul' := by intro c a; apply Subtype.ext; ext <;> simp

/-- The canonical inclusion of the second carrier into an orthogonal sum. -/
def orthogonalSumInr (L : IntegralLattice V) (M : IntegralLattice W) :
    M →ₗ[ℤ] L.orthogonalSum M where
  toFun b := ⟨(0, b), Submodule.mem_prod.mpr ⟨L.carrier.zero_mem, b.property⟩⟩
  map_add' := by intro a b; apply Subtype.ext; ext <;> simp
  map_smul' := by intro c a; apply Subtype.ext; ext <;> simp

/-- The canonical first projection from the carrier of an orthogonal sum. -/
def orthogonalSumFst (L : IntegralLattice V) (M : IntegralLattice W) :
    L.orthogonalSum M →ₗ[ℤ] L :=
  (LinearMap.fst ℤ L M).comp (orthogonalSumCarrierEquiv L M).toLinearMap

/-- The canonical second projection from the carrier of an orthogonal sum. -/
def orthogonalSumSnd (L : IntegralLattice V) (M : IntegralLattice W) :
    L.orthogonalSum M →ₗ[ℤ] M :=
  (LinearMap.snd ℤ L M).comp (orthogonalSumCarrierEquiv L M).toLinearMap

/-- The first inclusion is `a ↦ (a, 0)` on ambient vectors. -/
@[simp] theorem orthogonalSumInl_apply (L : IntegralLattice V) (M : IntegralLattice W) (a : L) :
    (orthogonalSumInl L M a : V × W) = ((a : V), 0) := by
  rfl

/-- The second inclusion is `b ↦ (0, b)` on ambient vectors. -/
@[simp] theorem orthogonalSumInr_apply (L : IntegralLattice V) (M : IntegralLattice W) (b : M) :
    (orthogonalSumInr L M b : V × W) = (0, (b : W)) := by
  rfl

/-- The first projection is the first component of the carrier-product equivalence. -/
@[simp] theorem orthogonalSumFst_apply (L : IntegralLattice V) (M : IntegralLattice W)
    (p : L.orthogonalSum M) :
    orthogonalSumFst L M p = (orthogonalSumCarrierEquiv L M p).1 := (rfl)

/-- The second projection is the second component of the carrier-product equivalence. -/
@[simp] theorem orthogonalSumSnd_apply (L : IntegralLattice V) (M : IntegralLattice W)
    (p : L.orthogonalSum M) :
    orthogonalSumSnd L M p = (orthogonalSumCarrierEquiv L M p).2 := (rfl)

/-- The carrier-product equivalence sends the first inclusion of `a` to `(a, 0)`. -/
@[simp]
theorem orthogonalSumCarrierEquiv_inl (L : IntegralLattice V) (M : IntegralLattice W) (a : L) :
    orthogonalSumCarrierEquiv L M (orthogonalSumInl L M a) = (a, 0) := by
  apply Prod.ext <;> apply Subtype.ext <;> simp [orthogonalSumCarrierEquiv]

/-- The carrier-product equivalence sends the second inclusion of `b` to `(0, b)`. -/
@[simp]
theorem orthogonalSumCarrierEquiv_inr (L : IntegralLattice V) (M : IntegralLattice W) (b : M) :
    orthogonalSumCarrierEquiv L M (orthogonalSumInr L M b) = (0, b) := by
  apply Prod.ext <;> apply Subtype.ext <;> simp [orthogonalSumCarrierEquiv]

/-- The first component of the carrier-product equivalence, read in the ambient space, is the first
coordinate. -/
@[simp]
theorem coe_orthogonalSumCarrierEquiv_fst (L : IntegralLattice V) (M : IntegralLattice W)
    (p : L.orthogonalSum M) : ((orthogonalSumCarrierEquiv L M p).1 : V) = p.val.1 := by
  simp [orthogonalSumCarrierEquiv]

/-- The second component of the carrier-product equivalence, read in the ambient space, is the
second coordinate. -/
@[simp]
theorem coe_orthogonalSumCarrierEquiv_snd (L : IntegralLattice V) (M : IntegralLattice W)
    (p : L.orthogonalSum M) : ((orthogonalSumCarrierEquiv L M p).2 : W) = p.val.2 := by
  simp [orthogonalSumCarrierEquiv]

/-- The product of carrier bases is a basis of the orthogonal sum carrier. -/
noncomputable def orthogonalSumBasis {I : Type w} {J : Type x} (L : IntegralLattice V)
    (M : IntegralLattice W) (e : Basis I ℤ L) (f : Basis J ℤ M) :
    Basis (I ⊕ J) ℤ (L.orthogonalSum M) :=
  (e.prod f).map (orthogonalSumCarrierEquiv L M).symm

/-- The product basis at a left index is the first inclusion of the corresponding basis vector. -/
@[simp]
theorem orthogonalSumBasis_apply_inl {I : Type w} {J : Type x} (L : IntegralLattice V)
    (M : IntegralLattice W) (e : Basis I ℤ L) (f : Basis J ℤ M) (i : I) :
    orthogonalSumBasis L M e f (Sum.inl i) = orthogonalSumInl L M (e i) := by
  apply (orthogonalSumCarrierEquiv L M).injective
  simp [orthogonalSumBasis]

/-- The product basis at a right index is the second inclusion of the corresponding basis vector. -/
@[simp]
theorem orthogonalSumBasis_apply_inr {I : Type w} {J : Type x} (L : IntegralLattice V)
    (M : IntegralLattice W) (e : Basis I ℤ L) (f : Basis J ℤ M) (j : J) :
    orthogonalSumBasis L M e f (Sum.inr j) = orthogonalSumInr L M (f j) := by
  apply (orthogonalSumCarrierEquiv L M).injective
  simp [orthogonalSumBasis]

/-- The integral form of an orthogonal sum is the sum of its two component forms. -/
@[simp]
theorem integralForm_orthogonalSum (L : IntegralLattice V) (M : IntegralLattice W)
    (p q : L.orthogonalSum M) :
    (L.orthogonalSum M).integralForm p q =
      L.integralForm (orthogonalSumFst L M p) (orthogonalSumFst L M q) +
        M.integralForm (orthogonalSumSnd L M p) (orthogonalSumSnd L M q) := by
  apply Int.cast_injective (α := ℚ)
  simp only [Int.cast_add, integralForm_cast, orthogonalSum_form, LinearMap.BilinForm.prod_apply,
    orthogonalSumFst_apply, orthogonalSumSnd_apply, coe_orthogonalSumCarrierEquiv_fst,
    coe_orthogonalSumCarrierEquiv_snd]

/-- The integral norm of an orthogonal-sum vector is the sum of its component norms. -/
@[simp]
theorem integralNorm_orthogonalSum (L : IntegralLattice V) (M : IntegralLattice W)
    (p : L.orthogonalSum M) :
    (L.orthogonalSum M).integralNorm p =
      L.integralNorm (orthogonalSumFst L M p) +
        M.integralNorm (orthogonalSumSnd L M p) := by
  simpa only [integralNorm_apply] using integralForm_orthogonalSum L M p p

/-- An orthogonal sum is even exactly when both summands are even. -/
@[simp]
theorem isEven_orthogonalSum_iff (L : IntegralLattice V) (M : IntegralLattice W) :
    (L.orthogonalSum M).IsEven ↔ L.IsEven ∧ M.IsEven := by
  classical
  let e := Module.Free.chooseBasis ℤ L
  let f := Module.Free.chooseBasis ℤ M
  constructor
  · intro h
    have hs := (isEven_iff_basis (L.orthogonalSum M) (orthogonalSumBasis L M e f)).mp h
    exact ⟨(isEven_iff_basis L e).mpr fun i ↦ by
        simpa using hs (Sum.inl i),
      (isEven_iff_basis M f).mpr fun j ↦ by
        simpa using hs (Sum.inr j)⟩
  · rintro ⟨hL, hM⟩
    apply (isEven_iff_basis (L.orthogonalSum M) (orthogonalSumBasis L M e f)).mpr
    intro i
    rcases i with i | j
    · simpa using (isEven_iff_basis L e).mp hL i
    · simpa using (isEven_iff_basis M f).mp hM j

/-- The ambient form of an orthogonal sum is nondegenerate exactly when both summand forms are. -/
theorem nondegenerate_orthogonalSum_iff (L : IntegralLattice V) (M : IntegralLattice W) :
    (L.orthogonalSum M).form.Nondegenerate ↔
      L.form.Nondegenerate ∧ M.form.Nondegenerate := by
  rw [orthogonalSum_form, LinearMap.BilinForm.nondegenerate_prod_iff]

/-- The orthogonal sum of two nondegenerate integral lattices is nondegenerate. -/
instance instIsNondegenerateOrthogonalSum (L : IntegralLattice V) (M : IntegralLattice W)
    [L.IsNondegenerate] [M.IsNondegenerate] : (L.orthogonalSum M).IsNondegenerate :=
  ⟨(L.nondegenerate_orthogonalSum_iff M).mpr
    ⟨L.form_nondegenerate, M.form_nondegenerate⟩⟩

/-- An orthogonal sum of integral lattices is nondegenerate exactly when both summands are. -/
@[simp]
theorem isNondegenerate_orthogonalSum_iff (L : IntegralLattice V) (M : IntegralLattice W) :
    (L.orthogonalSum M).IsNondegenerate ↔ L.IsNondegenerate ∧ M.IsNondegenerate := by
  refine ⟨fun h ↦ ?_, fun ⟨hL, hM⟩ ↦ inferInstance⟩
  obtain ⟨hL, hM⟩ := (L.nondegenerate_orthogonalSum_iff M).mp h.nondegenerate
  exact ⟨⟨hL⟩, ⟨hM⟩⟩

/-! ## Radical and signature -/

/-- The positive index of an orthogonal sum is the sum of the positive indices. -/
@[simp]
theorem sigPos_orthogonalSum (L : IntegralLattice V) (M : IntegralLattice W) :
    (L.orthogonalSum M).sigPos = L.sigPos + M.sigPos := by
  let _ := L.finiteDimensional
  let _ := M.finiteDimensional
  rw [sigPos, orthogonalSum_form,
    LinearMap.BilinForm.toQuadraticMap_prod,
    QuadraticForm.sigPos_prod]

/-- The negative index of an orthogonal sum is the sum of the negative indices. -/
@[simp]
theorem sigNeg_orthogonalSum (L : IntegralLattice V) (M : IntegralLattice W) :
    (L.orthogonalSum M).sigNeg = L.sigNeg + M.sigNeg := by
  let _ := L.finiteDimensional
  let _ := M.finiteDimensional
  rw [sigNeg, orthogonalSum_form,
    LinearMap.BilinForm.toQuadraticMap_prod,
    QuadraticForm.sigNeg_prod]

/-! ## Isometries of orthogonal sums -/

section Isometry

variable {X : Type w} {Y : Type x} {U : Type y} {Z : Type z}
variable [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
variable [AddCommGroup U] [Module ℚ U] [AddCommGroup Z] [Module ℚ Z]

namespace Isometry

variable {L : IntegralLattice V} {M : IntegralLattice W}
variable {L' : IntegralLattice X} {M' : IntegralLattice Y}

/-- The orthogonal sum of two integral-lattice isometries. -/
def orthogonalSum (f : Isometry L L') (g : Isometry M M') :
    Isometry (L.orthogonalSum M) (L'.orthogonalSum M') where
  toIsometryEquiv :=
    { toLinearEquiv := (f : V ≃ₗ[ℚ] X).prodCongr (g : W ≃ₗ[ℚ] Y)
      map_app' := by
        intro p q
        simp only [orthogonalSum_form, LinearMap.BilinForm.prod_apply]
        exact congrArg₂ (· + ·) (f.map_app p.1 q.1) (g.map_app p.2 q.2) }
  map_carrier := by
    -- Expose the restricted product linear map to reuse `LinearMap.prodMap_map_prod`.
    change (L.carrier.prod M.carrier).map
        (LinearMap.prodMap (((f : V ≃ₗ[ℚ] X).restrictScalars ℤ).toLinearMap)
          (((g : W ≃ₗ[ℚ] Y).restrictScalars ℤ).toLinearMap)) =
      L'.carrier.prod M'.carrier
    rw [LinearMap.prodMap_map_prod, f.map_carrier, g.map_carrier]

end Isometry

end Isometry

end TauCeti.IntegralLattice
