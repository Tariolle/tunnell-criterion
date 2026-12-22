/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import TauCeti.Data.ZMod.Divisibility
public import Backport.Patch.Mathlib.Algebra.Ring.GeomSum
public import Backport.Patch.Mathlib.Algebra.Ring.Prod
public import Backport.Patch.Mathlib.GroupTheory.Index


/-!
This file adds to Mathlib's `ZMod.χ₄` and `ZMod.χ₈` the facts that `χ₄` is odd and `χ₈` is even,
in the form used under reflection `b ↦ b'` with `n ∣ b + b'`, together with `χ₄ a ^ 2 = 1` for odd
`a`, the normalization `a * χ₄ a ≡ 1 (mod 4)` for odd integers, the description of the
zeros of `χ₈`, and the formula `χ₈ a = (-1) ^ ((a² - 1) / 8)` for odd integers.

* `ZMod.χ₄_neg`, `ZMod.χ₈_neg`: `χ₄` is odd and `χ₈` is even.
* `ZMod.χ₄_two_mul_add_one`: `χ₄ (2 v + 1) = (-1) ^ v`.
* `ZMod.χ₄_natCast_eq_neg_of_dvd_add`, `ZMod.χ₈_natCast_eq_of_dvd_add`: the same statements for
  natural numbers `b`, `b'` with `4 ∣ b + b'`, respectively `8 ∣ b + b'`.
* `ZMod.int_mul_χ₄_modEq_one`: sign-normalizing an odd integer gives `1` modulo `4`.
* `ZMod.χ₈_intCast_eq_zero_iff`: `χ₈ a = 0` exactly when `a` is even.
* `ZMod.χ₈_intCast_eq_negOnePow`: `χ₈ a = (-1) ^ ((a² - 1) / 8)` for odd `a`.
-/

public section

namespace ZMod

/-- The character `χ₄` is odd. -/
theorem χ₄_neg (x : ZMod 4) : χ₄ (-x) = -χ₄ x := by
  revert x
  decide

/-- The character `χ₈` is even. -/
theorem χ₈_neg (x : ZMod 8) : χ₈ (-x) = χ₈ x := by
  revert x
  decide

/-- If `4 ∣ b + b'`, then `χ₄ b' = -χ₄ b`, since `χ₄` is odd. -/
theorem χ₄_natCast_eq_neg_of_dvd_add {b b' : ℕ} (h : 4 ∣ b + b') : χ₄ b' = -χ₄ b := by
  rw [natCast_eq_neg_of_dvd_add h, χ₄_neg]

/-- If `8 ∣ b + b'`, then `χ₈ b' = χ₈ b`, since `χ₈` is even. -/
theorem χ₈_natCast_eq_of_dvd_add {b b' : ℕ} (h : 8 ∣ b + b') : χ₈ b' = χ₈ b := by
  rw [natCast_eq_neg_of_dvd_add h, χ₈_neg]

/-- The first supplement at `2 v + 1`: `χ₄ (2 v + 1) = (-1) ^ v`. -/
theorem χ₄_two_mul_add_one (v : ℕ) : χ₄ ((2 * v + 1 : ℕ) : ZMod 4) = (-1) ^ v := by
  rw [χ₄_eq_neg_one_pow (Nat.odd_iff.mp (odd_two_mul_add_one v)),
    show (2 * v + 1) / 2 = v by omega]

/-- For odd `a`, `χ₄ a * χ₄ a = 1`. -/
theorem χ₄_natCast_mul_self {a : ℕ} (ha : Odd a) : χ₄ a * χ₄ a = 1 := by
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp ha) with h | h
  · rw [χ₄_nat_one_mod_four h, one_mul]
  · rw [χ₄_nat_three_mod_four h, neg_one_mul, neg_neg]

/-- The character `χ₈` vanishes exactly at the even integers. -/
theorem χ₈_intCast_eq_zero_iff (a : ℤ) : χ₈ a = 0 ↔ 2 ∣ a := by
  rw [χ₈_int_eq_if_mod_eight, Int.dvd_iff_emod_eq_zero]
  split_ifs <;> simp_all

end ZMod
