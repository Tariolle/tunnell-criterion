/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Complex.Log


/-!
Mathlib characterises equality of complex exponentials by `Complex.exp_eq_exp_iff_exists_int`:
`exp x = exp y` if and only if `x - y ∈ 2 π i ℤ`. This file records the forms of the sufficient
condition used for the factors `exp (π i x)` of theta series and modular forms, where the
period is `2` in the variable `x`, and for the additive character `e(x) = exp (2 π i x)`, where
the period is `1`. Conversely, if `exp (π x i)` is real for a real number `x`, then `x` is an
integer, and the parity of `x` is the sign of `exp (π x i)`.

Two logarithms of the same number differ by `2 π i k` for an integer `k`, so dividing them by
`2 π i` and using them as coefficients of a vector `v` changes the result by `k • v`. Near
`z₀ ^ m`, the expression `log z₀ + (1 / m) log (t / z₀ ^ m)` is a logarithm of an `m`-th root of
`t`; it is continuous in `t` near `z₀ ^ m`, unlike the principal root.

* `Complex.exp_pi_mul_I_mul_eq_of_sub_eq`: `exp (π i a) = exp (π i b)` whenever `a - b` is an
  even integer.
* `Complex.exists_int_eq_of_exp_pi_mul_I_eq`: if `exp (π x i)` is real for real `x`, then
  `x` is an integer `k` and `exp (π x i) = (-1) ^ k`.
* `Complex.exp_two_pi_mul_I_mul_add_intCast`: `exp (2 π i (z + k)) = exp (2 π i z)` for an
  integer `k`.
* `Complex.exp_two_pi_mul_I_mul_eq_one_iff`: `exp (2 π i z) = 1` iff `z` is an integer.
* `Complex.exp_neg_two_pi_mul_I_mul_add_intCast`: `exp (-(2 π i (z + k))) = exp (-(2 π i z))` for
  an integer `k`.
* `Complex.exp_neg_two_pi_mul_I_mul_intCast_add_mul_I`: `exp (-2 π i (k + y i)) = exp (2 π y)` for
  an integer `k` and real `y`.
* `Complex.exp_neg_two_pi_mul_I_mul_eq_one_iff`: `exp (-2 π i z) = 1` iff `z` is an integer.
* `Complex.exp_neg_two_pi_mul_I_mul_ne_one_of_im_ne_zero`,
  `Complex.exp_neg_two_pi_mul_I_mul_ne_one_of_re_mem_Ioo`,
  `Complex.exp_neg_two_pi_mul_I_mul_intCast_add_ne_one_of_abs_re_lt_one`: pole-exclusion lemmas
  for `exp (-2 π i z) - 1` off the real axis, strictly between integers, and near an integer.
* `Complex.exp_two_pi_mul_I_mul_pow`: `(exp (2π i a)) ^ n = exp (2π i n a)` for `a : ℂ` and `n : ℕ`.
* `Complex.norm_exp_two_pi_mul_I_mul_ofReal`: `‖exp (2 π i x)‖ = 1` for real `x`.
* `Complex.norm_exp_two_pi_mul_ofReal_mul_I`: the same with the factors ordered `2 π x i`.
* `Complex.exp_two_pi_mul_I_mul_ofReal_eq_one_iff`: `exp (2 π i x) = 1` for real `x` if and
  only if `x` is an integer.
* `Complex.exists_div_two_pi_I_smul_eq_add_zsmul`: if `exp a = exp b`, then
  `(a / 2πi) • v = (b / 2πi) • v + k • v` for an integer `k`.
* `Complex.exp_log_add_inv_mul_log_div_pow`: `exp (log z₀ + (1 / m) log (t / z₀ ^ m))` is an
  `m`-th root of every `t ≠ 0`.
* `Complex.eq_of_exp_eq_of_abs_im_sub_lt`, `Complex.eq_of_exp_eq_of_norm_sub_lt`: local
  injectivity of `exp` when `|(a - b).im| < 2 π` or `‖a - b‖ < 2 π`.
-/

public section

open Real

namespace Complex

/-- `exp (π i a) = exp (π i b)` whenever `a - b` is an even integer. -/
theorem exp_pi_mul_I_mul_eq_of_sub_eq {a b : ℂ} {m : ℤ} (h : a - b = 2 * m) :
    cexp (π * I * a) = cexp (π * I * b) :=
  exp_eq_exp_iff_exists_int.mpr ⟨m, by linear_combination (π * I) * h⟩

/-- `e(z + k) = e(z)` for `e(z) = exp (2 π i z)` and an integer `k`. -/
@[simp]
theorem exp_two_pi_mul_I_mul_add_intCast (z : ℂ) (k : ℤ) :
    cexp (2 * π * I * (z + k)) = cexp (2 * π * I * z) := by
  rw [mul_add, exp_add, mul_comm (2 * π * I) (k : ℂ), exp_int_mul_two_pi_mul_I, mul_one]

end Complex
