/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- Mathlib does not expose the finite-set definition needed for scalar invariance.

public import Mathlib.Basic.Sign.Basic
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import TauCeti.LinearAlgebra.BilinearForm.PosSemidef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.QuadraticForm.Prod
public import TauCeti.LinearAlgebra.QuadraticForm.PosDef
public import TauCeti.LinearAlgebra.QuadraticForm.Radical
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Order.SupIndep
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import TauCeti.LinearAlgebra.BilinearForm.Diagonalization
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.QuadraticForm.Prod
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs


/-!
This file characterizes positive and negative semidefiniteness by the vanishing of the
opposite index of inertia. It also characterizes positive-definiteness by the negative
index and the radical. These are convenient consequences of Sylvester's law of inertia which
complement Mathlib's definitions of `QuadraticMap.PosDef`, `sigPos`, and `sigNeg`.

It also proves that restriction to a subspace cannot increase either index of inertia, that an
orthogonal family of vectors of positive (or negative) square bounds the corresponding index, that
quotienting a quadratic form by its radical preserves both indices, and that multiplication by a
positive scalar preserves both indices while multiplication by a negative scalar exchanges them; a
form which a linear automorphism negates has equal indices.
Finally, both indices are additive under orthogonal products and over complementary
polar-orthogonal subspaces (in particular over `W` and `W^⊥` when a reflexive bilinear form is
nondegenerate on `W`), restriction to a subspace of codimension `c` lowers each index by at most
`c`, and an orthogonal family of vectors of positive (negative) square has at most as many members
as the positive (negative) index.

* `QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero`: nonnegativity is characterized by
  vanishing negative index of inertia.
* `QuadraticForm.forall_nonpos_iff_sigPos_eq_zero`: nonpositivity is characterized by
  vanishing positive index of inertia.
* `QuadraticForm.exists_submodule_finrank_eq_sigPos_and_posDef` and
  `QuadraticForm.exists_submodule_finrank_eq_sigNeg_and_negDef`: a definite subspace of dimension
  the corresponding index of inertia exists, without finite-dimensionality.
* `QuadraticForm.sigPos_eq_zero_of_not_finite` and `QuadraticForm.sigNeg_eq_zero_of_not_finite`:
  both indices of inertia vanish when the space is not finite.
* `QuadraticForm.sigPos_restrict_le`: restriction to a subspace cannot increase the
  positive index of inertia.
* `QuadraticForm.sigNeg_restrict_le`: restriction to a subspace cannot increase the
  negative index of inertia.
* `QuadraticForm.card_le_sigPos_of_isOrthoᵢ` and `QuadraticForm.card_le_sigNeg_of_isOrthoᵢ`: a
  family of pairwise orthogonal vectors of positive (resp. negative) square bounds the positive
  (resp. negative) index of inertia from below.
* `QuadraticForm.sigPos_smul_of_pos` and `QuadraticForm.sigNeg_smul_of_pos`: positive scaling
  preserves both indices.
* `QuadraticForm.sigPos_smul_of_neg` and `QuadraticForm.sigNeg_smul_of_neg`: negative scaling
  exchanges the two indices.
* `QuadraticForm.sigNeg_eq_sigPos_of_comp_eq_neg`: a form negated by a linear automorphism has
  equal indices of inertia.
* `QuadraticForm.sigNeg_eq_sigPos_of_isCompl`: a form vanishing on two complementary submodules
  has equal indices of inertia.
* `QuadraticForm.sigPos_lift_radical`: quotienting by the radical preserves the positive
  index of inertia.
* `QuadraticForm.sigNeg_lift_radical`: quotienting by the radical preserves the negative
  index of inertia.
* `QuadraticForm.sigPos_lift` and `QuadraticForm.sigNeg_lift`: more generally, quotienting by any
  subspace of the radical preserves both indices of inertia.
* `QuadraticForm.sigPos_comp_of_surjective` and `QuadraticForm.sigNeg_comp_of_surjective`: pulling
  a form back along a surjective linear map preserves both indices of inertia.
* `QuadraticForm.sigPos_prod` and `QuadraticForm.sigNeg_prod`: the indices of
  inertia are additive under orthogonal products.
* `QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot`: positive-definiteness
  is characterized by vanishing negative index and trivial radical.
* `QuadraticForm.sigPos_add_sigNeg_of_nondegenerate`: the two indices of inertia of a
  nondegenerate quadratic form add up to the dimension.
* `QuadraticForm.sigPos_eq_finrank_of_isCompl` and `QuadraticForm.sigNeg_eq_finrank_of_isCompl`:
  a nondegenerate form vanishing on two complementary subspaces `A` and `B` has both indices of
  inertia equal to `dim A`.
* `QuadraticForm.sigPos_eq_finrank_of_isCompl_of_posDef` and
  `QuadraticForm.sigNeg_eq_finrank_of_isCompl_of_negDef`: a form which is positive (negative)
  definite on `A` and negative (positive) semidefinite on a complement of `A` has positive
  (negative) index of inertia `dim A`.
* `QuadraticForm.sigNeg_eq_finrank_of_injective`: the same for a form which is negative definite
  and nonnegative on the preimages, under an injective map, of two independent subspaces of its
  range whose dimensions add up to `dim M`.
* `QuadraticForm.sigPos_le_sigPos_restrict_add` and `QuadraticForm.sigNeg_le_sigNeg_restrict_add`:
  restriction to a subspace of codimension `c` lowers each index of inertia by at most `c`.
* `QuadraticForm.sigPos_eq_add_of_isCompl` and `QuadraticForm.sigNeg_eq_add_of_isCompl`: the
  indices of inertia are additive over two complementary polar-orthogonal subspaces.
* `LinearMap.BilinForm.sigPos_toQuadraticMap_eq_add_restrict_orthogonal` and
  `LinearMap.BilinForm.sigNeg_toQuadraticMap_eq_add_restrict_orthogonal`: for a reflexive form
  nondegenerate on `W`, the indices of inertia of `W` and `W^⊥` add up.
* `LinearMap.BilinForm.sigPos_sigNeg_restrict_span_of_neg` and
  `LinearMap.BilinForm.sigPos_sigNeg_restrict_span_of_pos`: the indices of inertia of a line
  spanned by a vector of negative or positive square.
* `LinearMap.BilinForm.card_le_sigPos_toQuadraticMap_of_iIsOrtho` and
  `LinearMap.BilinForm.card_le_sigNeg_toQuadraticMap_of_iIsOrtho`: an orthogonal family of
  vectors of positive (negative) square has at most `sigPos` (`sigNeg`) members.
* `LinearMap.BilinForm.sign_det_toMatrix_eq_neg_one_pow_sigNeg`: over a linearly ordered field,
  the Gram determinant of a symmetric nondegenerate form has sign `(-1) ^ sigNeg` in every basis.

* W. Ebeling, *Lattices and Codes*, Chapter 1.
-/

public section

open Finset QuadraticMap

namespace QuadraticForm

section CommRing

variable {R M : Type*} [CommRing R] [LinearOrder R] [AddCommGroup M] [Module R M]

variable [IsStrictOrderedRing R]

end CommRing

section Field

variable {K M : Type*} [Field K] [LinearOrder K] [AddCommGroup M] [Module K M]

end Field

variable {K M : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup M] [Module K M] [FiniteDimensional K M]

/-- A quadratic form is nonnegative exactly when its negative index of inertia vanishes. -/
theorem forall_nonneg_iff_sigNeg_eq_zero (Q : _root_.QuadraticForm K M) :
    (∀ x, 0 ≤ Q x) ↔ sigNeg Q = 0 := by
  constructor
  · intro hQ
    have h := sigPos_add_finrank_le_of_nonpos (Q := -Q) (V := ⊤) (fun x _ ↦ by
      simp only [neg_apply]
      exact neg_nonpos.mpr (hQ x))
    rw [sigPos_neg, finrank_top] at h
    omega
  · intro hsig x
    by_contra hlt
    have hQx : 0 < -Q x := neg_pos.mpr (not_le.mp hlt)
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [map_zero, neg_zero] at hQx
      exact lt_irrefl 0 hQx
    have hpos : ((-Q).restrict (Submodule.span K {x})).PosDef :=
      QuadraticMap.posDef_restrict_span_singleton (Q := -Q) hQx
    have hrank : Module.finrank K (Submodule.span K {x}) = 1 := finrank_span_singleton hx0
    have hle := le_sigNeg_of_negDef (Q := Q) hpos
    rw [hrank, hsig] at hle
    omega

section Prod

variable {M' : Type*} [AddCommGroup M'] [Module K M'] [FiniteDimensional K M']

/-- The sum of the positive indices of two quadratic forms is a lower bound for the positive
index of their orthogonal product. -/
private theorem add_sigPos_le_sigPos_prod (Q : _root_.QuadraticForm K M)
    (Q' : _root_.QuadraticForm K M') :
    sigPos Q + sigPos Q' ≤ sigPos (Q.prod Q') := by
  obtain ⟨U, hUrank, hUpos⟩ := exists_finrank_eq_sigPos_and_posDef Q
  obtain ⟨W, hWrank, hWpos⟩ := exists_finrank_eq_sigPos_and_posDef Q'
  have hprod : ((Q.prod Q').restrict (U.prod W)).PosDef := by
    rintro ⟨⟨u, w⟩, hu, hw⟩ hp
    simpa only [QuadraticMap.restrict_apply, QuadraticMap.prod_apply] using
      (hUpos.prod hWpos) (⟨u, hu⟩, ⟨w, hw⟩)
        (by simpa only [ne_eq, Subtype.ext_iff, Prod.mk_eq_zero, Submodule.coe_zero] using hp)
  calc
    sigPos Q + sigPos Q' = Module.finrank K U + Module.finrank K W := by
      rw [hUrank, hWrank]
    _ = Module.finrank K (U × W) := Module.finrank_prod.symm
    _ = Module.finrank K (U.prod W) := LinearEquiv.finrank_eq (Submodule.prodEquiv U W).symm
    _ ≤ sigPos (Q.prod Q') := le_sigPos_of_posDef (Q := Q.prod Q') hprod

/-- The sum of the negative indices of two quadratic forms is a lower bound for the negative
index of their orthogonal product. -/
private theorem add_sigNeg_le_sigNeg_prod (Q : _root_.QuadraticForm K M)
    (Q' : _root_.QuadraticForm K M') :
    sigNeg Q + sigNeg Q' ≤ sigNeg (Q.prod Q') := by
  have hneg : (-Q).prod (-Q') = -(Q.prod Q') := by
    ext p
    simp only [QuadraticMap.prod_apply, neg_apply, neg_add]
  simpa only [← sigPos_neg, hneg] using add_sigPos_le_sigPos_prod (-Q) (-Q')

/-- The positive index of inertia is additive under orthogonal products. -/
@[simp]
theorem sigPos_prod (Q : _root_.QuadraticForm K M) (Q' : _root_.QuadraticForm K M') :
    sigPos (Q.prod Q') = sigPos Q + sigPos Q' := by
  have hpos := add_sigPos_le_sigPos_prod Q Q'
  have hneg := add_sigNeg_le_sigNeg_prod Q Q'
  have hsum := _root_.QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q.prod Q')
  have hsumQ := _root_.QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q)
  have hsumQ' := _root_.QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q')
  have hrad : Module.finrank K (Q.prod Q').radical =
      Module.finrank K Q.radical + Module.finrank K Q'.radical := by
    let _ : Invertible (2 : K) := invertibleOfNonzero (by norm_num)
    rw [QuadraticMap.radical_prod, ← LinearEquiv.finrank_eq
      (Submodule.prodEquiv Q.radical Q'.radical).symm,
      Module.finrank_prod]
  rw [hrad, Module.finrank_prod] at hsum
  omega

/-- The negative index of inertia is additive under orthogonal products. -/
@[simp]
theorem sigNeg_prod (Q : _root_.QuadraticForm K M) (Q' : _root_.QuadraticForm K M') :
    sigNeg (Q.prod Q') = sigNeg Q + sigNeg Q' := by
  have hneg : (-Q).prod (-Q') = -(Q.prod Q') := by
    ext p
    simp only [QuadraticMap.prod_apply, neg_apply, neg_add]
  rw [← sigPos_neg, ← hneg, sigPos_prod, sigPos_neg, sigPos_neg]

end Prod

end QuadraticForm

namespace QuadraticForm

variable {K M : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup M]
  [Module K M] [FiniteDimensional K M]

section Comp

variable {N : Type*} [AddCommGroup N] [Module K N]

end Comp

end QuadraticForm

namespace LinearMap.BilinForm

open _root_.QuadraticForm

variable {K M : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup M] [Module K M] [FiniteDimensional K M]

/-- A symmetric bilinear form is positive-semidefinite if and only if the negative index of its
associated quadratic form vanishes. -/
@[grind =]
theorem isPosSemidef_iff_sigNeg_eq_zero (B : LinearMap.BilinForm K M) (hB : B.IsSymm) :
    B.IsPosSemidef ↔ _root_.sigNeg B.toQuadraticMap = 0 := by
  rw [isPosSemidef_iff_forall_nonneg B hB]
  simpa only [LinearMap.BilinMap.toQuadraticMap_apply] using
    QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero B.toQuadraticMap

/-- The quadratic form of a symmetric bilinear form is positive-definite if and only if the
kernel of the bilinear form and the negative index of the quadratic form both vanish. -/
@[grind =]
theorem posDef_toQuadraticMap_iff_finrank_ker_eq_zero_and_sigNeg_eq_zero
    (B : LinearMap.BilinForm K M) (hB : B.IsSymm) :
    B.toQuadraticMap.PosDef ↔ Module.finrank K B.ker = 0 ∧ _root_.sigNeg B.toQuadraticMap = 0 := by
  rw [posDef_toQuadraticMap_iff_isPosSemidef_and_nondegenerate B hB,
    isPosSemidef_iff_sigNeg_eq_zero B hB,
    LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot,
    Submodule.finrank_eq_zero, and_comm]

end LinearMap.BilinForm
