/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.Init
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring
public import Backport.Patch.Mathlib.Algebra.Ring.Parity
public import Backport.Patch.Mathlib.Order.Hom.Basic


/-!
Passing from `m` to `m + 1` either increases the remainder `m % n` by one, keeping the quotient
`m / n`, or, when `m % n + 1 = n`, resets the remainder to `0` and increases the quotient by one.
These are the integer counterparts of `Nat.succ_div_of_not_dvd` and `Nat.succ_div_of_dvd`, phrased
by the remainder so that they apply to the periodic indexing `m ↦ (m / n, m % n)`.

* `Int.add_one_ediv_of_emod_add_one_lt`, `Int.add_one_emod_of_emod_add_one_lt`: if
  `m % n + 1 < n` then `(m + 1) / n = m / n` and `(m + 1) % n = m % n + 1`.
* `Int.add_one_ediv_of_emod_add_one_eq`, `Int.add_one_emod_of_emod_add_one_eq`: if
  `m % n + 1 = n` then `(m + 1) / n = m / n + 1` (for `n ≠ 0`) and `(m + 1) % n = 0`.
* `Int.ediv_add_sub_ediv_eq_zero_or_one`: the quotient by `N` rises by `0` or `1` when the
  numerator rises by `d ∈ [0, N]`.
* `Int.sq_emod_eight`: every integer square has remainder `0`, `1`, or `4` modulo `8`.
* `Int.sq_mul_emod_four_eq_zero_or_one`: multiplying a residue `0` or `1` modulo `4`
  by a square preserves this property.
* `TauCeti.natCast_mul_sub_div`: reflecting `x ↦ T - x` reflects the quotient of `b x` by `T`:
  `⌊b (T - x) / T⌋ = b - 1 - ⌊b x / T⌋` for `x ≤ T` with `T ∤ b x`.
-/

public section

namespace Int

variable {m n : ℤ}

/-- Every integer square has remainder `0`, `1`, or `4` modulo `8`. -/
theorem sq_emod_eight (a : ℤ) : a ^ 2 % 8 = 0 ∨ a ^ 2 % 8 = 1 ∨ a ^ 2 % 8 = 4 := by
  have hs : a ^ 2 % 8 = (a % 8) ^ 2 % 8 := (Int.mod_modEq a 8).symm.pow 2
  have h : a % 8 = 0 ∨ a % 8 = 1 ∨ a % 8 = 2 ∨ a % 8 = 3 ∨ a % 8 = 4 ∨ a % 8 = 5 ∨
      a % 8 = 6 ∨ a % 8 = 7 := by omega
  rcases h with h | h | h | h | h | h | h | h <;> rw [hs, h] <;> norm_num

/-- For `D ≡ 0, 1 mod 4` and any integer `f`, `f² D ≡ 0, 1 mod 4`. -/
theorem sq_mul_emod_four_eq_zero_or_one {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1) (f : ℤ) :
    f ^ 2 * D % 4 = 0 ∨ f ^ 2 * D % 4 = 1 := by
  rw [Int.mul_emod, Int.sq_emod_four]
  rcases hD with hd | hd
  · simp [hd]
  · simp only [hd, mul_one]
    omega

end Int

namespace TauCeti

end TauCeti
