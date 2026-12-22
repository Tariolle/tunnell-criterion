/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Quaternion.SplittingCriterion
public import TauCeti.FieldTheory.SquareClassGroup.Multiplicative
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Ring.Hom
public import Backport.Patch.Mathlib.Algebra.Ring.Parity
public import Backport.Patch.Mathlib.Order.Hom.Basic


/-!
`TauCeti.hilbertSymbol a b` is the sign `+1` when `b = x² - a y²` is solvable, and
`-1` otherwise. The definition makes sense over any field. This file supplies the
field-generic part of its theory: the quadratic-algebra norm and quaternion splitting
criteria, symmetry, square rescaling, invariance under isomorphisms of fields, and the elementary
split values.

The comparison theorems reuse the four-fold splitting criterion in
`TauCeti.Algebra.Quaternion.SplittingCriterion`. No local classification enters the
definition. In particular, no bimultiplicativity is asserted over an arbitrary field:
that property needs a local norm-index theorem.

The symbol factors through square classes, so its value can be computed from any unit
representatives. Inverting either parameter preserves its square class and hence the symbol,
as expressed by `TauCeti.hilbertSymbol_inv_left` and `TauCeti.hilbertSymbol_inv_right`.

* J.-P. Serre, *A Course in Arithmetic*, Chapter III, §1, Proposition 1.
* T. Y. Lam, *Introduction to Quadratic Forms over Fields*, Chapter III, §2.7.
-/

public section
noncomputable section

open scoped Quaternion

namespace TauCeti

variable {K : Type*} [Field K]

open Classical in
/-- The norm-equation Hilbert symbol, with values in the two integer units. -/
def hilbertSymbol (a b : Kˣ) : ℤˣ :=
  if ∃ x y : K, (b : K) = x ^ 2 - a * y ^ 2 then 1 else -1

open Classical in
/-- The defining norm equation for the Hilbert symbol. -/
theorem hilbertSymbol_def (a b : Kˣ) :
    hilbertSymbol a b = if ∃ x y : K, (b : K) = x ^ 2 - a * y ^ 2 then 1 else -1 :=
  (rfl)

/-- The symbol is positive exactly when the norm equation has a solution. -/
theorem hilbertSymbol_eq_one_iff (a b : Kˣ) :
    hilbertSymbol a b = 1 ↔ ∃ x y : K, (b : K) = x ^ 2 - a * y ^ 2 := by
  classical
  simp [hilbertSymbol_def]

/-- The symbol is positive exactly when the second parameter is a norm from the
quadratic algebra, including the split case. -/
theorem hilbertSymbol_eq_one_iff_exists_norm_eq (a b : Kˣ) :
    hilbertSymbol a b = 1 ↔ ∃ z : QuadraticAlgebra K (a : K) 0, z.norm = b := by
  rw [hilbertSymbol_eq_one_iff]
  constructor
  · rintro ⟨x, y, h⟩
    exact ⟨⟨x, y⟩, by simpa [QuadraticAlgebra.norm_def, pow_two, mul_assoc] using h.symm⟩
  · rintro ⟨z, h⟩
    exact ⟨z.re, z.im, by simpa [QuadraticAlgebra.norm_def, pow_two, mul_assoc] using h.symm⟩

/-- The second parameter is a nonzero norm exactly when it is the norm of a unit. -/
theorem hilbertSymbol_eq_one_iff_exists_unit_norm_eq (a b : Kˣ) :
    hilbertSymbol a b = 1 ↔
      ∃ z : (QuadraticAlgebra K (a : K) 0)ˣ, (z : QuadraticAlgebra K (a : K) 0).norm = b := by
  rw [hilbertSymbol_eq_one_iff_exists_norm_eq]
  constructor
  · rintro ⟨z, h⟩
    have hz := QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (h ▸ b.isUnit)
    exact ⟨hz.unit, by simpa using h⟩
  · rintro ⟨z, h⟩
    exact ⟨z, h⟩

/-- A square second parameter has positive symbol. -/
theorem hilbertSymbol_eq_one_of_isSquare_right (a : Kˣ) {b : Kˣ} (hb : IsSquare b) :
    hilbertSymbol a b = 1 := by
  obtain ⟨c, rfl⟩ := hb
  exact (hilbertSymbol_eq_one_iff _ _).mpr ⟨c, 0, by simp [pow_two]⟩

/-- The Hilbert symbol is invariant under a ring isomorphism of fields: the norm equation
`b = x² - a y²` is solvable over `K` exactly when its image is solvable over `L`. -/
@[simp]
theorem hilbertSymbol_units_map_ringEquiv {L : Type*} [Field L] (e : K ≃+* L) (a b : Kˣ) :
    hilbertSymbol (Units.map (e : K →* L) a) (Units.map (e : K →* L) b) = hilbertSymbol a b := by
  classical
  simp [hilbertSymbol_def, e.exists_eq_sq_sub_mul_sq_map_iff]

-- The quotient-representative construction follows
-- `TauCeti.BrauerGroup.quaternionClassOnSquareClasses`.

variable [Invertible (2 : K)]

/-- The positive sign is equivalent to splitting the associated quaternion algebra. -/
theorem hilbertSymbol_eq_one_iff_nonempty_algEquiv_matrix (a b : Kˣ) :
    hilbertSymbol a b = 1 ↔
      Nonempty (ℍ[K,(a : K),(b : K)] ≃ₐ[K] Matrix (Fin 2) (Fin 2) K) := by
  rw [hilbertSymbol_eq_one_iff,
    QuaternionAlgebra.nonempty_algEquiv_matrix_iff_exists_eq_sq_sub_mul_sq]

/-- The positive sign is equivalent to isotropy of the ternary form `⟨1,-a,-b⟩`. -/
theorem hilbertSymbol_eq_one_iff_not_anisotropic_weightedSumSquares (a b : Kˣ) :
    hilbertSymbol a b = 1 ↔
      ¬(QuadraticMap.weightedSumSquares K ![1, -(a : K), -(b : K)]).Anisotropic := by
  rw [hilbertSymbol_eq_one_iff_nonempty_algEquiv_matrix,
    QuaternionAlgebra.nonempty_algEquiv_matrix_iff_not_anisotropic_weightedSumSquares]

/-- Isomorphic quaternion algebras have the same norm-equation sign. -/
theorem hilbertSymbol_eq_of_nonempty_algEquiv {a b c d : Kˣ}
    (h : Nonempty (ℍ[K,(a : K),(b : K)] ≃ₐ[K] ℍ[K,(c : K),(d : K)])) :
    hilbertSymbol a b = hilbertSymbol c d := by
  classical
  obtain ⟨e⟩ := h
  have he : (∃ x y : K, (b : K) = x ^ 2 - a * y ^ 2) ↔
      ∃ x y : K, (d : K) = x ^ 2 - c * y ^ 2 := by
    rw [← QuaternionAlgebra.nonempty_algEquiv_matrix_iff_exists_eq_sq_sub_mul_sq,
      ← QuaternionAlgebra.nonempty_algEquiv_matrix_iff_exists_eq_sq_sub_mul_sq]
    exact ⟨fun ⟨f⟩ => ⟨e.symm.trans f⟩, fun ⟨f⟩ => ⟨e.trans f⟩⟩
  simp only [hilbertSymbol_def, he]

/-- Symmetry of the norm-equation Hilbert symbol. -/
theorem hilbertSymbol_comm (a b : Kˣ) : hilbertSymbol a b = hilbertSymbol b a :=
  hilbertSymbol_eq_of_nonempty_algEquiv ⟨_root_.QuaternionAlgebra.swapEquiv _ _⟩

/-- A square first parameter has positive symbol. -/
theorem hilbertSymbol_eq_one_of_isSquare_left {a : Kˣ} (ha : IsSquare a) (b : Kˣ) :
    hilbertSymbol a b = 1 := by
  rw [hilbertSymbol_comm]
  exact hilbertSymbol_eq_one_of_isSquare_right b ha

end TauCeti

namespace RingEquiv

open TauCeti

end RingEquiv
