
import TauTrack.CentralValue32.Lemniscate
import TauTrack.S56.CentralValue27Mellin
import TauTrack.GrossZagier.TunnellQuaternions


/-!
With `f = η(4z)²η(8z)²` (`eta32FormGamma0`, a cusp form of weight 2 on `Γ₀(32)`; the same function
as `eta32Form` on `Γ₁(32)`), and `G = lemG`, the sum of `P(w²)²·P(w⁴)²` on the real interval:

* `L_eta32_one_eq_two_pi_mellin`: `L(f, 1) = 2π·∫₀^∞ f(iy) dy` (Mathlib's
  `ModularForm.L_apply_of_ne_zero` and `CuspForm.Λ_eq_mellin`).
* `rep_lemSeries`, `ofReal_lemG`: `lemSeries` represents `∏(1 − q²ⁿ)²·∏(1 − q⁴ⁿ)²` on the unit
  disc, and `lemG w` is its value at a real `w` with `|w| < 1`.
* `eta32Form_I_mul`: `f(iy) = e^{−2πy}·G(e^{−4πy})` for `y > 0`.
* `integral_lemG_eq`: the substitution `w = e^{−4πy}`:
  `∫₀¹ w^{−1/2}·G(w) dw = 4π·∫₀^∞ e^{−2πy}·G(e^{−4πy}) dy`.
* `mellinSide`: **`L(f, 1) = (1/2)·∫₀¹ w^{−1/2}·G(w) dw`**.
-/

open Complex MeasureTheory Set
open UpperHalfPlane hiding I
open TauCeti ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup PowerSeries
open scoped Real

namespace TauTrack.CentralValue32

open TauTrack TauTrack.S52 TauTrack.S54 TauTrack.S56 TauTrack.GrossZagier.TunnellQuaternions

/-! ### The central value as a Mellin integral -/

/-- **`L(f, 1) = 2π·∫₀^∞ f(iy) dy`** for `f = η(4z)²η(8z)²` on `Γ₀(32)`. -/
theorem L_eta32_one_eq_two_pi_mellin :
    ModularForm.L two_pos eta32FormGamma0 1 =
      2 * π * ∫ t in Ioi (0 : ℝ), eta32Form (ofComplex (I * t)) := by
  rw [ModularForm.L_apply_of_ne_zero _ _ one_ne_zero, CuspForm.Λ_eq_mellin, Gammaℂ_one, mellin,
    sub_self]
  have hcongr : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (0 : ℂ) • eta32FormGamma0 (ofComplex (I * t)) =
      ∫ t in Ioi (0 : ℝ), eta32Form (ofComplex (I * t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [cpow_zero, one_smul, coe_eta32FormGamma0]
  rw [hcongr]
  field_simp

/-! ### The form on the imaginary axis -/

/-- `lemSeries` represents `∏(1 − q²ⁿ)²·∏(1 − q⁴ⁿ)²` on the unit disc. -/
theorem rep_lemSeries :
    Rep lemSeries (fun q ↦ (∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1))) ^ 2 *
      (∏' n : ℕ, (1 - (q ^ 4) ^ (n + 1))) ^ 2) :=
  ((rep_expand Rep.euler 2 two_ne_zero).pow two_ne_zero).mul
    ((rep_expand Rep.euler 4 four_ne_zero).pow two_ne_zero)

/-- `lemG` at a real point of the unit interval is the value of the product. -/
theorem ofReal_lemG {x : ℝ} (hx : |x| < 1) :
    ((lemG x : ℝ) : ℂ) = (∏' n : ℕ, (1 - ((x : ℂ) ^ 2) ^ (n + 1))) ^ 2 *
      (∏' n : ℕ, (1 - ((x : ℂ) ^ 4) ^ (n + 1))) ^ 2 :=
  (rep_ofReal_rev rep_lemSeries hx).symm

/-- **`f(iy) = e^{−2πy}·G(e^{−4πy})`** for `y > 0`. -/
theorem eta32Form_I_mul {t : ℝ} (ht : 0 < t) :
    eta32Form (ofComplex (I * t)) =
      ((Real.exp (-(2 * π * t)) * lemG (Real.exp (-(4 * π * t))) : ℝ) : ℂ) := by
  have him : 0 < (I * (t : ℂ)).im := by simpa using ht
  have hx : |Real.exp (-(4 * π * t))| < 1 := by
    rw [abs_of_pos (Real.exp_pos _), ← Real.exp_zero]
    have := Real.pi_pos
    exact Real.exp_lt_exp.mpr (by nlinarith)
  have hsq : ((Real.exp (-(4 * π * t)) : ℝ) : ℂ) = ((Real.exp (-(2 * π * t)) : ℝ) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  rw [ofComplex_apply_of_im_pos him, eta32Form_eq_prod]
  change Function.Periodic.qParam 1 (I * (t : ℂ)) *
      (∏' n : ℕ, (1 - (Function.Periodic.qParam 1 (I * (t : ℂ)) ^ 4) ^ (n + 1))) ^ 2 *
      (∏' n : ℕ, (1 - (Function.Periodic.qParam 1 (I * (t : ℂ)) ^ 8) ^ (n + 1))) ^ 2 = _
  rw [qParam_I_mul, Complex.ofReal_mul, ofReal_lemG hx, hsq]
  have h4 : (((Real.exp (-(2 * π * t)) : ℝ) : ℂ) ^ 2) ^ 2 =
      ((Real.exp (-(2 * π * t)) : ℝ) : ℂ) ^ 4 := by ring
  have h8 : (((Real.exp (-(2 * π * t)) : ℝ) : ℂ) ^ 2) ^ 4 =
      ((Real.exp (-(2 * π * t)) : ℝ) : ℂ) ^ 8 := by ring
  rw [h4, h8, mul_assoc]

/-- `L(f, 1) = 2π·∫₀^∞ e^{−2πy}·G(e^{−4πy}) dy`, a real integral. -/
theorem L_eta32_one_eq_integral :
    ModularForm.L two_pos eta32FormGamma0 1 = ((2 * π * ∫ t in Ioi (0 : ℝ),
      Real.exp (-(2 * π * t)) * lemG (Real.exp (-(4 * π * t))) : ℝ) : ℂ) := by
  rw [L_eta32_one_eq_two_pi_mellin]
  have hcongr : ∫ t in Ioi (0 : ℝ), eta32Form (ofComplex (I * t)) =
      ∫ t in Ioi (0 : ℝ),
        ((Real.exp (-(2 * π * t)) * lemG (Real.exp (-(4 * π * t))) : ℝ) : ℂ) :=
    setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ eta32Form_I_mul ht
  rw [hcongr, integral_complex_ofReal]
  push_cast
  rfl

/-! ### The substitution `w = e^{−4πy}` -/

theorem image_exp_neg_Ioi :
    (fun t : ℝ ↦ Real.exp (-(4 * π * t))) '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
  have hpi := Real.pi_pos
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨Real.exp_pos _, ?_⟩
    have ht' : (0 : ℝ) < t := ht
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by nlinarith)
  · rintro ⟨h0, h1⟩
    refine ⟨-Real.log x / (4 * π), ?_, ?_⟩
    · have hl : Real.log x < 0 := Real.log_neg h0 h1
      show (0 : ℝ) < -Real.log x / (4 * π)
      exact div_pos (by linarith) (by positivity)
    · show Real.exp (-(4 * π * (-Real.log x / (4 * π)))) = x
      rw [show -(4 * π * (-Real.log x / (4 * π))) = Real.log x by field_simp]
      exact Real.exp_log h0

/-- `∫₀¹ w^{−1/2}·G(w) dw = 4π·∫₀^∞ e^{−2πy}·G(e^{−4πy}) dy`. -/
theorem integral_lemG_eq :
    ∫ x in (0 : ℝ)..1, x ^ (-(1 / 2) : ℝ) * lemG x =
      4 * π * ∫ t in Ioi (0 : ℝ),
        Real.exp (-(2 * π * t)) * lemG (Real.exp (-(4 * π * t))) := by
  have hpi := Real.pi_pos
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← image_exp_neg_Ioi]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (f' := fun t ↦ -(4 * π) * Real.exp (-(4 * π * t)))]
  · rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    have habs : |-(4 * π) * Real.exp (-(4 * π * t))| = 4 * π * Real.exp (-(4 * π * t)) := by
      rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 4 * π),
        abs_of_pos (Real.exp_pos _)]
    have hrpow : Real.exp (-(4 * π * t)) ^ (-(1 / 2) : ℝ) = Real.exp (2 * π * t) := by
      rw [← Real.exp_mul]
      congr 1
      ring
    have hmul : Real.exp (-(4 * π * t)) * Real.exp (2 * π * t) = Real.exp (-(2 * π * t)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    simp only [smul_eq_mul]
    rw [habs, hrpow, ← hmul]
    ring
  · intro t _
    have h1 : HasDerivAt (fun t : ℝ ↦ -(4 * π) * t) (-(4 * π)) t := by
      simpa using (hasDerivAt_id t).const_mul (-(4 * π))
    have h2 := h1.exp
    have hfun : (fun t : ℝ ↦ Real.exp (-(4 * π * t))) = fun t ↦ Real.exp (-(4 * π) * t) := by
      funext s
      congr 1
      ring
    have hval : -(4 * π) * Real.exp (-(4 * π * t)) = Real.exp (-(4 * π) * t) * -(4 * π) := by
      rw [mul_comm]
      congr 2
      ring
    rw [hfun, hval]
    exact h2.hasDerivWithinAt
  · intro a _ b _ hab
    have := Real.exp_injective hab
    have h4 : (4 * π) ≠ 0 := by positivity
    have : 4 * π * a = 4 * π * b := by linarith
    exact mul_left_cancel₀ h4 this

/-! ### The Mellin side -/

/-- **`L(f, 1) = (1/2)·∫₀¹ w^{−1/2}·G(w) dw`** for `f = η(4z)²η(8z)²`, `G(w) = P(w²)²·P(w⁴)²`. -/
theorem mellinSide :
    ModularForm.L two_pos eta32FormGamma0 1 =
      (((1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1, x ^ (-(1 / 2) : ℝ) * lemG x : ℝ) : ℂ) := by
  rw [L_eta32_one_eq_integral, integral_lemG_eq]
  congr 1
  ring

end TauTrack.CentralValue32
