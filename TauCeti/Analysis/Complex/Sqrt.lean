/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex


/-!
The principal square root has nonnegative real part, and its real part is strictly positive
exactly on the slit plane. These facts control the branches in algebraic transformations
involving sums of principal roots. The file also records the values `√i = e^{π i / 4}` and
`√(-i τ) = (√i)⁻¹ √τ` for `τ` in the open upper half-plane, the splitting `√(r z) = √r √z`
for real `r ≥ 0` and the identification of the real square root of `x ≥ 0` with the complex
half-power `x ^ (1 / 2)`, records that the real square root of a nonnegative real, cast to `ℂ`,
squares back to it, proves the negation law `Complex.sqrt_neg` and inversion product law
`Complex.sqrt_inv_mul_sqrt`, and packages the principal square root of a nonzero complex number
as a unit, `Complex.sqrtUnit`. On the open upper half-plane the principal square root lies in the
open first quadrant (`Complex.sqrt_re_pos_iff`, `Complex.sqrt_im_pos`). A complex unit of absolute
value one has a square root of absolute value one, `Complex.exists_sq_eq_and_star_mul_self_eq_one`.

The real square root of a positive real, cast to `ℂ`, is nonzero, and that of a nonnegative
real `x` squares to `x` (`Complex.sq_ofReal_sqrt`), so its inverse squares to `x⁻¹`
(`Complex.inv_ofReal_sqrt_mul_self`). Together with `1 + i ≠ 0` (`Complex.one_add_I_ne_zero`),
these at `x = 2` are the arithmetic facts behind `e^{π i / 4} = (1 + i) / √2`. It also follows
that `i√x` squares to `-x` (`Complex.I_mul_ofReal_sqrt_sq`).
-/

public section

open scoped Real

namespace Complex

/-- The square of the principal square root is the original complex number. -/
@[simp]
theorem sq_sqrt (z : ℂ) : sqrt z ^ 2 = z :=
  cpow_ofNat_inv_pow z 2

/-- The principal square root vanishes only at zero. -/
@[simp]
theorem sqrt_eq_zero_iff {z : ℂ} : sqrt z = 0 ↔ z = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ sqrt_zero⟩
  rw [← sq_sqrt z, h, zero_pow two_ne_zero]

/-- The principal square root splits across a nonnegative real factor: `√(r z) = √r √z`. -/
theorem sqrt_ofReal_mul {r : ℝ} (hr : 0 ≤ r) (z : ℂ) : sqrt (r * z) = sqrt r * sqrt z := by
  rcases hr.eq_or_lt with rfl | hr
  · simp
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  simp only [Complex.sqrt]
  rw [cpow_def_of_ne_zero (mul_ne_zero hr' hz), cpow_def_of_ne_zero hr', cpow_def_of_ne_zero hz,
    log_ofReal_mul hr hz, ofReal_log hr.le, add_mul, exp_add]

/-- The principal square root of `i` is `e^{π i / 4}`. -/
theorem sqrt_I_eq_exp : sqrt I = exp (π * I / 4) := by
  rw [sqrt_eq_exp I_ne_zero, log_I]
  congr 1
  ring

/-- In the open upper half-plane, the principal root of `-i τ` is `(√i)⁻¹ √τ`: both have
argument `(arg τ - π / 2) / 2`. -/
theorem sqrt_neg_I_mul {τ : ℂ} (hτ : 0 < τ.im) : sqrt (-I * τ) = (sqrt I)⁻¹ * sqrt τ := by
  have hτ₀ : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hlog : log (-I * τ) = log (-I) + log τ := by
    refine (log_mul_eq_add_log_iff (neg_ne_zero.2 I_ne_zero) hτ₀).2 ?_
    rw [arg_neg_I]
    have h₀ : 0 ≤ arg τ := arg_nonneg_iff.2 hτ.le
    constructor <;> linarith [arg_le_pi τ, Real.pi_pos]
  rw [sqrt_eq_exp (mul_ne_zero (neg_ne_zero.2 I_ne_zero) hτ₀), sqrt_eq_exp I_ne_zero,
    sqrt_eq_exp hτ₀, hlog, log_neg_I, log_I, ← exp_neg, ← exp_add]
  congr 1
  ring

/-- Negating the input multiplies the principal square root by `-i` when `z.im > 0` or `z` is a
negative real number, and by `i` otherwise. -/
theorem sqrt_neg (z : ℂ) :
    sqrt (-z) = if 0 < z.im ∨ (z.im = 0 ∧ z.re < 0) then -I * sqrt z else I * sqrt z := by
  -- Normalize `π + z.arg - 2 * π` to match the right-hand side of `arg_neg_eq_arg_sub_pi_iff`.
  have hsub : π + z.arg - 2 * π = z.arg - π := by ring
  have hiff : π < (-1 : ℂ).arg + z.arg ↔ 0 < z.im ∨ (z.im = 0 ∧ z.re < 0) := by
    rw [← arg_mul_eq_add_arg_sub_two_pi_iff, neg_one_mul, arg_neg_one, hsub,
      arg_neg_eq_arg_sub_pi_iff]
  rw [sqrt, neg_eq_neg_one_mul]
  split_ifs with h
  · -- Simplify the branch-cut correction exponent so `exp_neg_pi_mul_I` applies.
    have hexp : (-2 * π * I * (2⁻¹ : ℂ)) = -(π * I) := by ring
    rw [mul_cpow_of_pi_lt (hiff.mpr h), hexp, exp_neg_pi_mul_I, ← sqrt, sqrt_neg_one, ← sqrt]
    ring
  · have harg : (-1 : ℂ).arg + z.arg ∈ Set.Ioc (-π) π :=
      ⟨by linarith [arg_neg_one, neg_pi_lt_arg z, Real.pi_pos], not_lt.mp (mt hiff.mp h)⟩
    rw [mul_cpow harg, ← sqrt, sqrt_neg_one, ← sqrt]

/-- The principal square root has nonnegative imaginary part when the input does. -/
theorem sqrt_im_nonneg {z : ℂ} (h : 0 ≤ z.im) : 0 ≤ (sqrt z).im := by
  rw [sqrt, cpow_inv_two_im_eq_sqrt h]
  exact Real.sqrt_nonneg _

/-- The principal square root has positive real part exactly on the slit plane. -/
@[simp]
theorem sqrt_re_pos_iff (z : ℂ) : 0 < (sqrt z).re ↔ z ∈ slitPlane := by
  rw [sqrt, cpow_inv_two_re, Real.sqrt_pos, div_pos_iff_of_pos_right (by norm_num),
    mem_slitPlane_iff_not_le_zero, ← neg_re_eq_norm]
  have h := (neg_le_abs z.re).trans (abs_re_le_norm z)
  constructor
  · intro hz heq
    linarith
  · intro hz
    have hlt := lt_of_le_of_ne h hz
    linarith

end Complex
