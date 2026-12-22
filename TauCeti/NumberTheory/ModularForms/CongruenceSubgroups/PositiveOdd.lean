/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Modular.Reduction
public import TauCeti.NumberTheory.Modular.ConjugateTranslation
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic


/-!
Theta transformation formulas obtained from quadratic Gauss sums initially apply to a matrix
`[a,b;c,d]` with `c > 0` and `a` positive and odd. These restrictions can be arranged using
translations, with two different ways of arranging the sign of `c`.

In `Γ₀(N)` one may negate the matrix, then left multiply by `T^j`, leaving its bottom row fixed
up to the common sign. In `Γ(N)` negation is generally unavailable: invert the matrix when
`c < 0`, then left multiply by `T^(jN)`. The translations remain in `Γ(N)`. In both cases `j`
can be nonnegative. The determinant equation ensures that an even translation step already has
odd initial entry `a`.

The zero lower-left entry is handled by the existing signed-translation decomposition
`TauCeti.ModularGroup.eq_T_zpow_or_eq_neg_T_zpow_of_c_eq_zero`. For `Γ(N)`, the exponent is a
multiple of `N`, and the negative sign can occur only when `N ∣ 2`.

* B. Schoeneberg, *Elliptic Modular Functions*, Chapter IX.
* W. Ebeling, *Lattices and Codes*, third edition, Chapter 3.
-/

public section

open Matrix Matrix.SpecialLinearGroup ModularGroup
open scoped MatrixGroups

namespace CongruenceSubgroup

/-- A matrix in `Γ₀(N)` with nonzero lower-left entry can be made to have positive lower-left
and positive odd upper-left entries by negation and a nonnegative translation. -/
theorem exists_pos_odd_of_mem_Gamma0 {N : ℕ} {A : SL(2, ℤ)} (hA : A ∈ Gamma0 N)
    (hc : A 1 0 ≠ 0) :
    ∃ B ∈ Gamma0 N, 0 < B 1 0 ∧ 0 < B 0 0 ∧ Odd (B 0 0) ∧
      ∃ j : ℕ, B = T ^ (j : ℤ) * A ∨ B = T ^ (j : ℤ) * (-A) := by
  have hpos (C : SL(2, ℤ)) (hC : C ∈ Gamma0 N) (hcC : 0 < C 1 0) :
      ∃ B ∈ Gamma0 N, 0 < B 1 0 ∧ 0 < B 0 0 ∧ Odd (B 0 0) ∧
        ∃ j : ℕ, B = T ^ (j : ℤ) * C := by
    obtain ⟨j, hj, hjo⟩ := C.exists_pos_odd_T_zpow_mul (m := 1) (one_dvd _) hcC
    simp only [Nat.cast_one, mul_one] at hj hjo
    have hrow := congrFun (T_pow_mul_apply_one (j : ℤ) C) 0
    refine ⟨T ^ (j : ℤ) * C, ?_, ?_, hj, hjo, j, rfl⟩
    · simpa only [Gamma0_mem, hrow] using hC
    · rwa [hrow]
  rcases hc.lt_or_gt with hc | hc
  · have hneg : -A ∈ Gamma0 N := by simpa [Gamma0_mem] using hA
    obtain ⟨B, hB, hBc, hBa, hBo, j, hj⟩ := hpos (-A) hneg (by simpa using neg_pos.mpr hc)
    exact ⟨B, hB, hBc, hBa, hBo, j, Or.inr hj⟩
  · obtain ⟨B, hB, hBc, hBa, hBo, j, hj⟩ := hpos A hA hc
    exact ⟨B, hB, hBc, hBa, hBo, j, Or.inl hj⟩

end CongruenceSubgroup
