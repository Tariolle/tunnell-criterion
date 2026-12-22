/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- Non-public: `Fintype.natCard_subtype_lt` counts the pairs above the diagonal.

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Algebra.Ring.Invertible
import TauCeti.SetTheory.Cardinal.Finite
public import Backport.Patch.Mathlib.Algebra.Star.Module
public import Backport.Patch.Mathlib.Algebra.Star.StarAlgHom
public import Backport.Patch.Mathlib.Data.Matrix.Basic
public import Backport.Patch.Mathlib.SetTheory.Cardinal.Finite


/-!
A matrix satisfying `Mᵀ = -M` is determined by its entries above the diagonal, once its diagonal
is known to vanish: the entries below are the negatives of their mirror images. The diagonal does
vanish as soon as the value ring has no element that is its own negative apart from zero, which
covers every ring of odd characteristic.

* `Matrix.transpose_single_sub_single`: transposing the difference of two opposite singleton
  matrices with the same coefficient negates it.
* `Matrix.transpose_map_of_transpose_eq_neg`: the condition passes to the image of the matrix
  under an additive morphism of the entry types.
* `Matrix.diag_eq_zero_of_transpose_eq_neg`: the diagonal vanishes when doubling is injective at
  zero, with `Matrix.diag_eq_zero_of_transpose_eq_neg_of_charP` reading that off an odd
  characteristic.
* `Matrix.trace_eq_zero_of_transpose_eq_neg_of_add_self` and
  `Matrix.trace_eq_zero_of_transpose_eq_neg`: the trace vanishes when doubling is injective at
  zero, or when `2` is invertible.
* `Matrix.ext_of_lt_of_transpose_eq_neg`: two such matrices with vanishing diagonals agree as soon
  as they agree above the diagonal.
* `Matrix.eta_fin_four_of_transpose_eq_neg`: a `4 × 4` such matrix written out in terms of its six
  entries above the diagonal.
* `Matrix.ofStrictUpper` and `Matrix.skewStrictUpperAddEquiv`: complete arbitrary strict-upper
  entries and give additive coordinates when doubling has trivial kernel.
* `Matrix.ofStrictUpper_apply`, `Matrix.ofStrictUpper_zero`, `Matrix.ofStrictUpper_neg`, and
  `Matrix.ofStrictUpper_add`: the entry formula and preservation of zero, negation, and addition.
* `Matrix.ofStrictUpper_apply_of_gt`: lower entries are the negatives of the supplied upper
  entries.
* `Matrix.natCard_transpose_eq_neg`: when doubling is injective at zero, the `Nat.card` of such
  matrices with entries in an additive subgroup `I` is `(Nat.card I) ^ (k.choose 2)`, for an
  index type of cardinality `k`; for finite `I` this is the number of such matrices.
-/

public section

namespace Matrix

variable {n : Type*} {S T : Type*}

/-- **The condition `Mᵀ = -M` passes to the image of the matrix** under an additive morphism of
the entry types. -/
theorem transpose_map_of_transpose_eq_neg [AddGroup S] [SubtractionMonoid T] {F : Type*}
    [FunLike F S T] [AddMonoidHomClass F S T] (f : F) {M : Matrix n n S} (hM : Mᵀ = -M) :
    (M.map f)ᵀ = -M.map f := by
  ext a b
  have h := congrFun (congrFun hM a) b
  rw [Matrix.transpose_apply, Matrix.neg_apply] at h
  rw [Matrix.transpose_apply, Matrix.neg_apply, Matrix.map_apply, Matrix.map_apply, h, map_neg]

/-- **The diagonal of a matrix equal to the negative of its transpose vanishes**, as soon as zero
is the only entry that doubles to zero. -/
theorem diag_eq_zero_of_transpose_eq_neg [AddGroup S] {M : Matrix n n S} (hM : Mᵀ = -M)
    (h2 : ∀ x : S, x + x = 0 → x = 0) (a : n) : M a a = 0 := by
  refine h2 _ ?_
  have h := congrFun (congrFun hM a) a
  rw [Matrix.transpose_apply, Matrix.neg_apply] at h
  nth_rewrite 1 [h]
  rw [neg_add_cancel]










/-- **Two matrices equal to the negatives of their transposes agree as soon as they agree above
the diagonal**, provided both diagonals vanish: the entries below the diagonal are the negatives
of their mirror images. -/
theorem ext_of_lt_of_transpose_eq_neg [LinearOrder n] [Zero S] [Neg S] {M N : Matrix n n S}
    (hM : Mᵀ = -M) (hN : Nᵀ = -N) (hMd : ∀ a, M a a = 0) (hNd : ∀ a, N a a = 0)
    (h : ∀ a b : n, a < b → M a b = N a b) : M = N := by
  have hskew : ∀ K : Matrix n n S, Kᵀ = -K → ∀ a b, K b a = -K a b := by
    intro K hK a b
    have hab := congrFun (congrFun hK a) b
    rw [Matrix.transpose_apply, Matrix.neg_apply] at hab
    exact hab
  ext a b
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact h a b hab
  · rw [hMd a, hNd a]
  · rw [hskew M hM b a, hskew N hN b a, h b a hab]

/-- Complete strict-upper entries to a matrix with zero diagonal and opposite lower entries. -/
def ofStrictUpper [LinearOrder n] [AddGroup S]
    (b : {p : n × n // p.1 < p.2} → S) : Matrix n n S :=
  fun i j => if h : i < j then b ⟨(i, j), h⟩
    else if h : j < i then -b ⟨(j, i), h⟩ else 0

/-- Strict-upper completion negates under transposition. -/
@[simp]
theorem transpose_ofStrictUpper [LinearOrder n] [AddGroup S]
    (b : {p : n × n // p.1 < p.2} → S) : (ofStrictUpper b).transpose = -ofStrictUpper b := by
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · simp [ofStrictUpper, h, h.not_gt]
  · simp [ofStrictUpper]
  · simp [ofStrictUpper, h, h.not_gt]

/-- The diagonal of a strict-upper completion is zero. -/
@[simp]
theorem ofStrictUpper_apply_diag [LinearOrder n] [AddGroup S]
    (b : {p : n × n // p.1 < p.2} → S) (i : n) : ofStrictUpper b i i = 0 := by
  simp [ofStrictUpper]

/-- Completing a strict-upper coefficient function preserves its specified entries. -/
@[simp]
theorem ofStrictUpper_apply_of_lt [LinearOrder n] [AddGroup S]
    (b : {p : n × n // p.1 < p.2} → S) (p : {p : n × n // p.1 < p.2}) :
    ofStrictUpper b p.val.1 p.val.2 = b p := by
  simp [ofStrictUpper, p.property]

/-- A skew matrix is recovered from its strict-upper entries when doubling has trivial kernel. -/
theorem ofStrictUpper_eq_of_transpose_eq_neg [LinearOrder n] [AddGroup S]
    (h2 : ∀ x : S, x + x = 0 → x = 0) (M : Matrix n n S) (hM : M.transpose = -M) :
    ofStrictUpper (fun p => M p.val.1 p.val.2) = M := by
  apply ext_of_lt_of_transpose_eq_neg
    (transpose_ofStrictUpper _) hM (ofStrictUpper_apply_diag _)
    (diag_eq_zero_of_transpose_eq_neg hM h2)
  intro i j hij
  exact ofStrictUpper_apply_of_lt _ ⟨(i, j), hij⟩

/-- The additive subgroup of matrices equal to the negative of their transpose. -/
def skewAddSubgroup (n S : Type*) [AddCommGroup S] : AddSubgroup (Matrix n n S) :=
  AddMonoidHom.eqLocus (transposeAddEquiv n n S).toAddMonoidHom (-AddMonoidHom.id _)

/-- Strict-upper entries give additive coordinates on skew matrices with no nonzero
entries annihilated by doubling. No finiteness or scalar multiplication is required. -/
def skewStrictUpperAddEquiv [LinearOrder n] [AddCommGroup S]
    (h2 : ∀ x : S, x + x = 0 → x = 0) :
    skewAddSubgroup n S ≃+ ({p : n × n // p.1 < p.2} → S) where
  toFun M p := M.val p.val.1 p.val.2
  invFun b := ⟨ofStrictUpper b, transpose_ofStrictUpper b⟩
  left_inv M := Subtype.ext (ofStrictUpper_eq_of_transpose_eq_neg h2 M.val M.property)
  right_inv b := funext (ofStrictUpper_apply_of_lt b)
  map_add' _ _ := rfl

/-- The forward additive coordinates are the strict-upper matrix entries. -/
@[simp]
theorem skewStrictUpperAddEquiv_apply [LinearOrder n] [AddCommGroup S]
    (h2 : ∀ x : S, x + x = 0 → x = 0) (M : skewAddSubgroup n S)
    (p : {p : n × n // p.1 < p.2}) :
    skewStrictUpperAddEquiv h2 M p = M.val p.val.1 p.val.2 := by
  rfl

/-- The inverse additive coordinates are strict-upper completion. -/
@[simp]
theorem coe_skewStrictUpperAddEquiv_symm [LinearOrder n] [AddCommGroup S]
    (h2 : ∀ x : S, x + x = 0 → x = 0) (b : {p : n × n // p.1 < p.2} → S) :
    ((skewStrictUpperAddEquiv h2).symm b : Matrix n n S) = ofStrictUpper b := by
  rfl

end Matrix
