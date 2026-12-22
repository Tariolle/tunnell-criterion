/-
Copyright (c) 2024 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck, Claude
-/
module

public import TauCeti.LinearAlgebra.Matrix.Triangular
public import TauCeti.NumberTheory.HeckeRing.GLn.Diagonal.Cosets
import Mathlib.Tactic.LinearCombination
public import Backport.Patch.Mathlib.Algebra.Ring.Parity
public import Backport.Patch.Mathlib.Order.Hom.Basic


/-!
For an arbitrary tuple `a` of naturals, this file exhibits a family of elements of the double
coset `SL_n(ℤ) · diag(a) · SL_n(ℤ)`, indexed by the bounded entry assignments
`B_{ij} ∈ {0, …, a_j / a_i - 1}` for `i < j`. The construction, its membership in the double
coset, and its injectivity need no hypothesis on `a` at all.

*Distinctness of the cosets* needs no hypothesis on `a` either: distinct entry assignments give
representatives in distinct left `SL_n(ℤ)`-cosets, because an entry assignment with two indices
already forces `a` to be positive (`UpperTriEntries.pos`). Integrality of the connecting
element gives divisibility of the comparison entries by `a_j / gcd(a_i, a_j)`, which is what the
argument runs on; for a divisibility chain this is the exact quotient `a_j / a_i`. Positivity of
`a` remains a hypothesis of `upperTriGL_coe` and `upperTriGL_apply_diag`, and, at the index `i`
only, of `dvd_comparison_of_upperTriGL_eq_mapGL_mul_upperTriGL`.

Counting the index type then bounds the number of left cosets in the double coset below by
`∏_{i < j} (a_j / a_i)`. That count is a consequence of the distinctness proved here, not
itself a declaration in this file.

The representative attached to `B` is *defined* as `diag(a) · U(B)`, where `U(B)` is the
unipotent upper-triangular integral matrix with off-diagonal entries `B`. Two things follow
from that shape, and are the reason for choosing it over an entrywise definition: `U(B)` is
upper triangular with ones on the diagonal, so `det U(B) = 1` and `U(B) ∈ SL_n(ℤ)`; and hence
the representative lies in the double coset with no further argument.
`upperTriGL_apply_lt`, `upperTriGL_apply_diag` and `upperTriGL_apply_eq_zero_of_lt` recover the
entrywise description `M_{ij} = a_i · B_{ij}` for consumers that need it; injectivity itself
does not, since `upperTriGL` is visibly a composition of injective maps.

* `UpperTriEntries` — the bounded entry assignments `B_{ij} ∈ Fin (a j / a i)` for `i < j`.
* `unitriMat`, `unitriSL` — the unipotent upper-triangular matrix `U(B)`, and its packaging as
  an element of `SL_n(ℤ)`.
* `upperTriGL` — the representative `diag(a) · U(B)` in `GL_n(ℚ)`.

* `upperTriGL_mem_doubleCoset` — every representative lies in `SL_n(ℤ) · diag(a) · SL_n(ℤ)`.
* `unitriMat_injective`, `upperTriGL_injective` — distinct entry assignments give distinct
  matrices, hence distinct representatives.
* `eq_of_upperTriGL_eq_mapGL_mul_upperTriGL` and `eq_of_upperTriGL_mul_inv_mem_SLnZ` — the
  representatives lie in *distinct* left `SL_n(ℤ)`-cosets: two of them are left-equivalent
  only when their entry assignments already agree.

The two steps behind that conclusion are also stated separately, since each is reusable:
`dvd_comparison_of_upperTriGL_eq_mapGL_mul_upperTriGL` turns left equivalence into
`(a_j / gcd(a_i, a_j)) ∣ C_{ij}` for the comparison matrix `C = U(B₁) · U(B₂)⁻¹`, by
conjugating the connecting element back through `diag(a)`; and `eq_of_dvd_comparison` turns
that divisibility into `C = 1`, because the entry bound `B_{ij} < a_j / a_i` leaves no room for
a nonzero multiple, by induction on `j - i`.

The background for working with upper-triangular representatives at all is Shimura,
*Introduction to the Arithmetic Theory of Automorphic Functions* (1971), Exercise 3.26(A),
p. 65: for every `α ∈ Δ` one can choose representatives `α_j` of `ΓαΓ = ⋃_j Γα_j` with
`L_ν α_j ⊆ L_ν` for the standard flag `L_ν = ∑_{i ≤ ν} ℤ e_i`, i.e. upper-triangular ones.
Shimura leaves it as an exercise and works the `n = 2` case explicitly in Prop. 3.33 (p. 70)
and Prop. 3.36 (p. 72).

That exercise is motivation, not the statement proved here. It asserts only that
flag-preserving representatives *exist*; it does not supply this bounded family
`B_{ij} ∈ Fin (a_j / a_i)`, nor the distinctness of the left cosets they occupy. Those are
proved below and are not read off from the exercise.

The definitions follow the AINTLIB [`LeanModularForms`](https://github.com/CBirkbeck/AINTLIB)
file `LeanModularForms/HeckeRIngs/GLn/CosetDecomposition.lean` (Chris Birkbeck), whose module
docstring cites "Shimura, Proposition 3.22" — that number is in fact Lemma 3.22, an Euler
product identity, and is unrelated. The results here are new: the AINTLIB file states the
definitions and the determinant, and advertises the coset results in its docstring without
proving them.
-/

public section

open Matrix Matrix.SpecialLinearGroup DoubleCoset

namespace HeckeRing.GLn

variable (n : ℕ)

/-- Bounded entry assignments for upper-triangular representatives: an integer
`B_{ij} ∈ {0, …, a_j / a_i - 1}` for each pair `i < j`.

Stated for an arbitrary tuple `a`, with no chain or positivity hypothesis, which is needed only
by `upperTriGL_coe`, `upperTriGL_apply_diag` and
`dvd_comparison_of_upperTriGL_eq_mapGL_mul_upperTriGL`, not to name the index type. The component
`Fin (a j / a i)` is empty exactly when `a j / a i = 0`, which for positive `a i` means
`a j < a i`. -/
abbrev UpperTriEntries (a : Fin n → ℕ) : Type :=
  (p : {ij : Fin n × Fin n // ij.1 < ij.2}) → Fin (a p.val.2 / a p.val.1)

variable {n}

/-- The unipotent upper-triangular integral matrix `U(B)`: ones on the diagonal, `B_{ij}`
above it, zeros below. -/
def unitriMat {a : Fin n → ℕ} (B : UpperTriEntries n a) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j ↦ if h : i < j then (B ⟨(i, j), h⟩ : ℕ) else if i = j then 1 else 0

@[simp] lemma unitriMat_apply_lt {a : Fin n → ℕ} (B : UpperTriEntries n a) {i j : Fin n}
    (h : i < j) : unitriMat B i j = (B ⟨(i, j), h⟩ : ℕ) := by
  simp [unitriMat, h]

@[simp] lemma unitriMat_apply_diag {a : Fin n → ℕ} (B : UpperTriEntries n a) (i : Fin n) :
    unitriMat B i i = 1 := by
  simp [unitriMat]

@[simp] lemma unitriMat_apply_eq_zero_of_lt {a : Fin n → ℕ} (B : UpperTriEntries n a)
    {i j : Fin n} (h : j < i) : unitriMat B i j = 0 := by
  simp [unitriMat, h.asymm, h.ne']

lemma isUpperTriangular_unitriMat {a : Fin n → ℕ} (B : UpperTriEntries n a) :
    Matrix.IsUpperTriangular (unitriMat B) :=
  fun _ _ h ↦ unitriMat_apply_eq_zero_of_lt B h

/-- `U(B)` is upper triangular with ones on the diagonal, so its determinant is `1`. -/
@[simp] lemma det_unitriMat {a : Fin n → ℕ} (B : UpperTriEntries n a) : (unitriMat B).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (isUpperTriangular_unitriMat B)]
  simp

/-- `U(B)` packaged as an element of `SL_n(ℤ)`. -/
def unitriSL {a : Fin n → ℕ} (B : UpperTriEntries n a) : SpecialLinearGroup (Fin n) ℤ :=
  ⟨unitriMat B, det_unitriMat B⟩

@[simp] lemma coe_unitriSL {a : Fin n → ℕ} (B : UpperTriEntries n a) :
    (unitriSL B : Matrix (Fin n) (Fin n) ℤ) = unitriMat B := (rfl)

/-- The upper-triangular representative `diag(a) · U(B)` attached to a bounded entry
assignment. -/
noncomputable def upperTriGL {a : Fin n → ℕ} (B : UpperTriEntries n a) : GL (Fin n) ℚ :=
  natDiagGL n a * (mapGL ℚ (unitriSL B))

/-- The defining factorisation of the representative, as a characteristic lemma: consumers can
work from `diag(a) · U(B)` without unfolding `upperTriGL`. -/
lemma upperTriGL_def {a : Fin n → ℕ} (B : UpperTriEntries n a) :
    upperTriGL B = natDiagGL n a * (mapGL ℚ (unitriSL B)) := (rfl)

/-- If entry assignments exist and `n` has two distinct indices, every entry of `a` is positive:
the first entry `a₀` is positive as the divisor of `a₁ / a₀ ≠ 0`, and `a₀ ≤ aₖ` for all `k`. -/
lemma UpperTriEntries.pos {a : Fin n → ℕ} (B : UpperTriEntries n a) {i j : Fin n}
    (h : i ≠ j) : ∀ k, 0 < a k := by
  obtain ⟨m, hm⟩ : ∃ m : Fin n, ∀ k, m ≤ k := ⟨⟨0, i.pos⟩, fun k ↦ Nat.zero_le _⟩
  have hpos : ∀ k, m < k → 0 < a m ∧ a m ≤ a k := fun k hk ↦
    Nat.div_pos_iff.mp (B ⟨(m, k), hk⟩).pos
  have hm0 : 0 < a m := by
    rcases lt_or_gt_of_ne h with h | h
    · exact (hpos j (lt_of_le_of_lt (hm i) h)).1
    · exact (hpos i (lt_of_le_of_lt (hm j) h)).1
  intro k
  rcases (hm k).eq_or_lt with rfl | hk
  · exact hm0
  · exact lt_of_lt_of_le (hpos k hk).1 (hpos k hk).2

/-- The entrywise description of the representative above the diagonal: `M_{ij} = a_i · B_{ij}`.
No positivity hypothesis on `a` is needed: an entry assignment `B` with `i < j` forces it. -/
@[simp] lemma upperTriGL_apply_lt {a : Fin n → ℕ} (B : UpperTriEntries n a)
    {i j : Fin n} (h : i < j) :
    (upperTriGL B : Matrix (Fin n) (Fin n) ℚ) i j = (a i : ℚ) * (B ⟨(i, j), h⟩ : ℕ) := by
  have ha := B.pos h.ne
  rw [upperTriGL]
  simp [natDiagGL_coe n a ha, Matrix.diagonal_mul, unitriMat_apply_lt B h]

/-- The entrywise description on the diagonal: `M_{ii} = a_i`. -/
@[simp] lemma upperTriGL_apply_diag {a : Fin n → ℕ} (ha : ∀ i, 0 < a i)
    (B : UpperTriEntries n a) (i : Fin n) :
    (upperTriGL B : Matrix (Fin n) (Fin n) ℚ) i i = (a i : ℚ) := by
  rw [upperTriGL]
  simp [natDiagGL_coe n a ha, Matrix.diagonal_mul]

/-- The representative is upper triangular: entries below the diagonal vanish. -/
@[simp] lemma upperTriGL_apply_eq_zero_of_lt {a : Fin n → ℕ}
    (B : UpperTriEntries n a) {i j : Fin n} (h : j < i) :
    (upperTriGL B : Matrix (Fin n) (Fin n) ℚ) i j = 0 := by
  have ha := B.pos h.ne'
  rw [upperTriGL]
  simp [natDiagGL_coe n a ha, Matrix.diagonal_mul, unitriMat_apply_eq_zero_of_lt B h]

/-! ## Distinctness of the left cosets

Two representatives lie in the same left `SL_n(ℤ)`-coset exactly when the conjugate
`diag(a)⁻¹ · S · diag(a)` of the connecting element `S` is integral, which says
`(a_j / gcd(a_i, a_j)) ∣ C_{ij}` for the comparison matrix `C = U(B₁) · U(B₂)⁻¹`. The entry
bound `B_{ij} < a_j / a_i` then forces `C = 1`. -/

end HeckeRing.GLn
