/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Algebra.Field.LinearFractional
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.RingTheory.Polynomial.Pochhammer
import TauCeti.Analysis.SpecialFunctions.Pow.Real
public import Backport.Patch.Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
Mathlib defines Euler's beta function `ProbabilityTheory.beta` by the Gamma quotient, and proves
that it is the value of `Complex.betaIntegral`, the complex-valued interval integral of
`t ^ (a - 1) * (1 - t) ^ (b - 1)` over `[0, 1]`. This file records the real-variable facts about
the real-valued beta integrand `t ^ (a - 1) * (1 - t) ^ (b - 1)` that a real-analysis consumer
needs: its interval integrability on `[0, 1]`, the value `Β(a, b)` of its
integral over `[0, 1]`, the derivative of the kernel `t ^ a * (1 - t) ^ b` it primitivises, and
the splitting of the integrand that raises the second parameter by one. Two parameter identities
for `Β` itself — symmetry and the unit step in the first parameter — are recorded alongside.

It also records Euler's *second* beta integral, the half-line form
`∫ x in Ioi 0, x ^ (a - 1) * (1 + x) ^ (-(a + b)) = Β(a, b)`, together with its integrability
statement, and specialises it to the Cauchy-type kernel `(1 + x ^ 2) ^ (-s)` on the whole line.

These are the analytic prerequisites of
`TauCeti/Analysis/SpecialFunctions/IncompleteBeta/Basic.lean`;
`TauCeti/Probability/Distributions/Beta/Basic.lean` uses the beta integral for its moment formula,
and `TauCeti/Probability/Distributions/StudentT/Basic.lean` normalizes its density with the
`(1 + x ^ 2) ^ (-s)` form of the second integral.

* `BoundedContinuousFunction.continuous_integral_rpow_mul_one_sub_rpow_mul` — the beta kernel
  integral against a bounded continuous function is continuous in the two positive shapes;
* `ProbabilityTheory.continuous_one_div_beta` — `1 / Β(a, b)` is continuous in the two positive
  shapes;
* `TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow` — interval integrability of the beta
  integrand between any two points of `[0, 1]`;
* `TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow` — interval integrability of a product
  of two power singularities `|x - p| ^ α * |x - q| ^ β` with exponents greater than `-1`;
* `TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff` — the sharp integrability criterion at both
  endpoints of the unit interval;
* `TauCeti.integral_rpow_mul_one_sub_rpow` — Euler's beta integral,
  `∫ t in 0..1, t ^ (a - 1) * (1 - t) ^ (b - 1) = Β(a, b)`;
* `TauCeti.hasDerivAt_rpow_mul_one_sub_rpow` — the derivative of `t ^ a * (1 - t) ^ b`;
* `TauCeti.integral_rpow_mul_one_sub_rpow_add_one_right` — raising the second parameter by one
  splits the integral as a difference;
* `TauCeti.intervalIntegrable_one_sub_rpow_rpow` and `TauCeti.integral_one_sub_rpow_rpow` — the
  power-substituted form `∫ t in 0..1, (1 - t ^ p) ^ (b - 1) = Β(p⁻¹, b) / p` of the beta
  integral, obtained by substituting `u = t ^ p`;
* `TauCeti.integrableOn_Ioo_one_sub_sq_rpow` and
  `TauCeti.integral_Ioo_one_sub_sq_rpow` — integrability and the value of the symmetric form
  `∫ x in (-1, 1), (1 - x²) ^ (a - 1) = Β(1/2, a)`;
* `TauCeti.integrableOn_rpow_mul_one_add_rpow_iff` and
  `TauCeti.integral_rpow_mul_one_add_rpow` — Euler's second beta integral and its sharp
  integrability criterion,
  `∫ x in Ioi 0, x ^ (a - 1) * (1 + x) ^ (-(a + b)) = Β(a, b)`;
* `TauCeti.integral_rpow_mul_one_add_sq_rpow` — the radial form
  `∫ y in Ioi 0, y ^ (s - 1) * (1 + y ^ 2) ^ (-r / 2) = Β(s / 2, (r - s) / 2) / 2` of the second
  integral, obtained by substituting `u = y ^ 2`;
* `TauCeti.integral_rpow_div_add` and `TauCeti.integrableOn_rpow_div_add` — the Mellin
  transform and integrability of `x ^ (s - 1) / (x + a)` for `0 < s < 1` and `0 < a`;
* `TauCeti.integral_rpow_neg_div_add` and `TauCeti.integrableOn_rpow_neg_div_add` — the same
  integral indexed by the exponent of the Stieltjes kernel,
  `∫ x in Ioi 0, x ^ (-s) / (x + a) = π / sin (π s) * a ^ (-s)`;
* `TauCeti.integral_rpow_div_one_add_sq` and `TauCeti.integral_rpow_div_sq_add_sq` — the Mellin
  transform `∫ y in Ioi 0, y ^ (s - 1) / (y ^ 2 + t ^ 2) = |t| ^ (s - 2) * π / (2 sin (π s / 2))`
  for `0 < s < 2`, by Euler's reflection formula, with
  `TauCeti.integrableOn_rpow_div_sq_add_sq` for its integrability;
* `TauCeti.integral_rpow_mul_div_sq_add_sq_sub_inv`,
  `TauCeti.integral_rpow_mul_div_sq_add_sq_sub_div_one_add_sq`, and
  `TauCeti.integral_mul_div_sq_add_sq_sub_div_one_add_sq` — the power-weighted integrals of the
  rational functions `y / (y ^ 2 + t ^ 2) - y⁻¹` and `t / (y ^ 2 + t ^ 2) - t / (1 + y ^ 2)`,
  reduced to the Mellin transform above; at exponent one the second has the logarithmic value
  `-(t log |t|)`;
* `TauCeti.integral_rpow_mul_inv_add_sub_inv_add_div_one_add_sq` and
  `TauCeti.integral_mul_inv_add_sub_inv_add_div_one_add_sq` — the Mellin integrals of the rational
  sine-compensated Laplace transform `(x + a)⁻¹ - x⁻¹ + a / (1 + x ^ 2)`, with a power formula
  for `0 < α < 2`, `α ≠ 1`, and the logarithmic value `a * log a` at exponent one;
* `TauCeti.inv_sq_smul_rpow_mul_one_add_rpow` — the change-of-variables identity relating the first
  and second beta-integral kernels under the chart `u ↦ u / (1 - u)`;
* `TauCeti.integrable_one_add_sq_rpow`, `TauCeti.integral_one_add_sq_rpow`,
  `TauCeti.integrable_one_add_sq_div_rpow`, and `TauCeti.integral_one_add_sq_div_rpow` — the
  Cauchy-type kernel `(1 + x ^ 2 / ν) ^ (-s)` is integrable on the line for `0 < ν` and
  `1 / 2 < s`, with total mass `√ν * Β(1 / 2, s - 1 / 2)`;
* `ProbabilityTheory.beta_comm` — symmetry of `Β`;
* `ProbabilityTheory.beta_one_half_left_eq_two_rpow_mul_beta_self` — Legendre's duplication
  formula as a relation between `Β(1/2, a)` and `Β(a, a)`;
* `ProbabilityTheory.beta_one_right_of_forall_ne`, `ProbabilityTheory.beta_one_left_of_forall_ne`
  — the values `Β(a, 1) = Β(1, a) = 1 / a` for `a` not a negative integer, with the simp forms
  `ProbabilityTheory.beta_one_right` and `ProbabilityTheory.beta_one_left` for `0 ≤ a`;
* `ProbabilityTheory.beta_add_one_left` — the unit step `Β(a + 1, b) = a / (a + b) * Β(a, b)`,
  and `ProbabilityTheory.beta_add_one_right`, the same step in the second parameter;
* `ProbabilityTheory.beta_add_one_sub_one_div` and `ProbabilityTheory.beta_add_two_sub_two_div` —
  the ratios `Β(a + 1, b - 1) / Β(a, b) = a / (b - 1)` and
  `Β(a + 2, b - 2) / Β(a, b) = a (a + 1) / ((b - 1) (b - 2))`;
* `ProbabilityTheory.beta_three_halves_three_halves` — the value `Β(3/2, 3/2) = π / 8`.
* `ProbabilityTheory.tendsto_natCast_mul_beta_atTop` — `n Β(n, s) → 0` along the natural numbers
  for `s > 1`;
* `ProbabilityTheory.natCast_mul_beta_natCast_inv_eq_choose` — the binomial coefficient
  `(m * Β(m, n))⁻¹ = (n + m - 1).choose m` at natural parameters with `m > 0`.

The proof of `TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow` transposes the argument of
Mathlib's `Complex.betaIntegral_convergent` and `Complex.betaIntegral_convergent_left` to the
real-valued setting: split `[0, 1]` at `1 / 2` and handle each endpoint singularity with
`intervalIntegral.intervalIntegrable_rpow'` against a factor that is continuous there, obtaining
the right half from the left one by the reflection `t ↦ 1 - t`. The proof of
`TauCeti.integral_rpow_mul_one_sub_rpow` adapts the normalization argument for
`ProbabilityTheory.betaMeasure` in Mathlib, `ProbabilityTheory.lintegral_betaPDF_eq_one`:
descend from `Complex.betaIntegral` by taking real parts.

The substitution `u = t ^ p` carries the open unit interval onto itself and is run through
`MeasureTheory.integral_image_eq_integral_abs_deriv_smul`, like the changes of variables below.

The chart `u ↦ u / (1 - u)` carries `(0, 1)` onto `(0, ∞)` and turns the first integrand into
the second; its substitution and integrability formulas come from `Analysis.Calculus.RealCharts`.
The chart `t ↦ √t` carries `(0, ∞)` onto itself and turns `(1 + x ^ 2) ^ (-s)` into the
second integrand with first parameter `1 / 2`, using
`MeasureTheory.integral_image_eq_integral_abs_deriv_smul`.
Full-line integrability is an instance of Mathlib's
`integrable_rpow_neg_one_add_norm_sq`, and the integral value folds the two halves of the line
together with `integral_comp_abs`. This symmetry identity is an equality of Bochner integrals
and does not assert integrability.

* [NIST Digital Library of Mathematical Functions, §5.12](https://dlmf.nist.gov/5.12).
-/

public section

namespace TauCeti

open Filter MeasureTheory ProbabilityTheory Set

variable {a b x : ℝ}

/-- Euler's beta integral, in real-valued interval form: for positive parameters the integral of
`t ^ (a - 1) * (1 - t) ^ (b - 1)` over `[0, 1]` is `Β(a, b)`. -/
theorem integral_rpow_mul_one_sub_rpow (ha : 0 < a) (hb : 0 < b) :
    ∫ t in (0 : ℝ)..1, t ^ (a - 1) * (1 - t) ^ (b - 1) = beta a b := by
  rw [beta_eq_betaIntegralReal a b ha hb, Complex.betaIntegral,
    intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    ← RCLike.re_to_complex, ← integral_re]
  · refine setIntegral_congr_fun measurableSet_Ioc fun t ⟨ht0, ht1⟩ ↦ ?_
    norm_cast
    rw [← Complex.ofReal_cpow, ← Complex.ofReal_cpow, RCLike.re_to_complex,
      Complex.re_mul_ofReal, Complex.ofReal_re]
    all_goals linarith
  · convert! Complex.betaIntegral_convergent (u := a) (v := b) (by simpa) (by simpa)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0 : ℝ) ≤ 1), IntegrableOn]

/-! ### The power substitution `u = t ^ p` -/

section PowerSubstitution

variable {p : ℝ}

/-- On the open unit interval, the power map `t ↦ t ^ p` has derivative `p * t ^ (p - 1)`. -/
private lemma hasDerivWithinAt_rpow_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivWithinAt (fun t : ℝ => t ^ p) (p * t ^ (p - 1)) (Ioo 0 1) t :=
  (Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')).hasDerivWithinAt

/-- A nonzero real power is injective on the open unit interval. -/
private lemma injOn_rpow_Ioo (hp : 0 < p) : InjOn (fun t : ℝ => t ^ p) (Ioo 0 1) :=
  (Real.rpow_left_injOn hp.ne').mono fun _ ht => ht.1.le

/-- Under the substitution `u = t ^ p` the beta integrand with first parameter `p⁻¹` becomes
`p * (1 - t ^ p) ^ (b - 1)`. -/
private lemma abs_deriv_rpow_smul (hp : 0 < p) (b : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    |p * t ^ (p - 1)| • ((t ^ p) ^ (p⁻¹ - 1) * (1 - t ^ p) ^ (b - 1)) =
      p * (1 - t ^ p) ^ (b - 1) := by
  have ht0 : 0 < t := ht.1
  rw [smul_eq_mul, abs_of_nonneg (by positivity), ← Real.rpow_mul ht0.le, mul_sub,
    mul_inv_cancel₀ hp.ne', mul_one]
  have hcancel : t ^ (p - 1) * t ^ (1 - p) = 1 := by
    rw [← Real.rpow_add ht0, sub_add_sub_cancel', sub_self, Real.rpow_zero]
  linear_combination p * (1 - t ^ p) ^ (b - 1) * hcancel

/-- **Euler's beta integral after the substitution `u = t ^ p`**: for positive `p` and `b`,
`∫ t in 0..1, (1 - t ^ p) ^ (b - 1) = Β(p⁻¹, b) / p`. -/
theorem integral_one_sub_rpow_rpow (hp : 0 < p) (hb : 0 < b) :
    ∫ t in (0 : ℝ)..1, (1 - t ^ p) ^ (b - 1) = beta p⁻¹ b / p := by
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun _ ht => hasDerivWithinAt_rpow_Ioo ht) (injOn_rpow_Ioo hp)
    (fun u : ℝ => u ^ (p⁻¹ - 1) * (1 - u) ^ (b - 1))
  rw [Real.image_rpow_Ioo_zero_one hp,
    setIntegral_congr_fun measurableSet_Ioo (fun _ ht => abs_deriv_rpow_smul hp b ht),
    integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
    setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow_mul_one_sub_rpow (inv_pos.2 hp) hb] at h
  rw [h, mul_div_cancel_left₀ _ hp.ne']

end PowerSubstitution

/-! ### Euler's second beta integral -/

section SecondIntegral

variable {s : ℝ}

/-! ### The Cauchy-type kernel `(1 + x ^ 2) ^ (-s)` -/

end SecondIntegral

end TauCeti

namespace BoundedContinuousFunction

open Filter MeasureTheory Set
open scoped Topology

end BoundedContinuousFunction

namespace ProbabilityTheory

variable {a b : ℝ}

end ProbabilityTheory
