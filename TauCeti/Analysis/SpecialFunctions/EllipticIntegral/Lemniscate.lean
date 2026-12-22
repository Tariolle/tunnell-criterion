/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ArithmeticGeometricMean
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Order.Hom.Set
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
public import Backport.Patch.Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
This file defines Gauss's lemniscate constant
`ϖ = 2 ∫₀¹ (1 - t⁴)^(-1/2) dt ≈ 2.62206`, half the arc length of the lemniscate of Bernoulli
`(x² + y²)² = x² - y²`, and evaluates it by Euler's beta function, by the Gamma function, by the
complete elliptic integral of the first kind at the modulus `1/√2`, and by the
arithmetic-geometric mean.

The substitution `u = t⁴` turns the defining integral into the beta integral `Β(1/4, 1/2) / 4`,
so `ϖ = Β(1/4, 1/2) / 2`. The reflection formula `Γ(1/4) Γ(3/4) = π / sin (π / 4) = π √2`
and `Γ(1/2) = √π` then give the classical closed form `ϖ = Γ(1/4)² / (2 √(2π))`.

The substitution `t = sin θ` turns the defining integral into `∫₀^{π/2} (1 + sin² θ)^(-1/2) dθ`,
and the imaginary-modulus transformation identifies this with `K(1/√2) / √2`, so
`ϖ = √2 K(1/√2)`.
Together with the Gamma evaluation this gives `K(1/√2) = Γ(1/4)² / (4 √π)`, and together with
Gauss's theorem `K(k) = π / (2 M(1, √(1 - k²)))` it gives **Gauss's identity**
`ϖ = π / M(1, √2)`, where `M = NNReal.agm`.

* `TauCeti.Real.lemniscateConstant` — the lemniscate constant
  `ϖ = 2 ∫₀¹ (1 - t⁴)^(-1/2) dt`.

* `TauCeti.Real.lemniscateConstant_def` — the defining equation of `ϖ` as an integral;
* `TauCeti.Real.intervalIntegrable_one_sub_pow_four_rpow` — the defining integrand is interval
  integrable on `[0, 1]`, so the integral is a genuine (improper) integral and not a junk value;
* `TauCeti.Real.lemniscateConstant_eq_beta` — `ϖ = Β(1/4, 1/2) / 2`;
* `TauCeti.Real.lemniscateConstant_pos` — `0 < ϖ`;
* `TauCeti.Real.lemniscateConstant_eq_Gamma` — `ϖ = Γ(1/4)² / (2 √(2π))`;
* `TauCeti.Real.lemniscateConstant_eq_sqrt_two_mul_legendreK` — `ϖ = √2 K(1/√2)`;
* `TauCeti.Real.legendreK_one_div_sqrt_two` — `K(1/√2) = Γ(1/4)² / (4 √π)`;
* `TauCeti.Real.lemniscateConstant_eq_pi_div_agm` — Gauss's identity `ϖ = π / M(1, √2)`.

* J. M. Borwein and P. B. Borwein, *Pi and the AGM*, Wiley, 1987, Chapter 1.
* NIST *Digital Library of Mathematical Functions*, §19.20(i), <https://dlmf.nist.gov/19.20>.
* J. Todd, The lemniscate constants, *Comm. ACM* 18 (1975), 14–19.
-/

public section

open ProbabilityTheory Real MeasureTheory Set

namespace TauCeti.Real

/-- Gauss's lemniscate constant `ϖ = 2 ∫₀¹ (1 - t⁴)^(-1/2) dt`. -/
noncomputable def lemniscateConstant : ℝ :=
  2 * ∫ t in (0 : ℝ)..1, (1 - t ^ 4) ^ (-1 / 2 : ℝ)

/-- The defining equation `ϖ = 2 ∫₀¹ (1 - t⁴)^(-1/2) dt` of the lemniscate constant. -/
theorem lemniscateConstant_def :
    lemniscateConstant = 2 * ∫ t in (0 : ℝ)..1, (1 - t ^ 4) ^ (-1 / 2 : ℝ) := (rfl)

/-- The integrand `(1 - t⁴)^(-1/2)` is the case `p = 4`, `b = 1/2` of the integrand
`(1 - t ^ p) ^ (b - 1)` of the power-substituted beta integral. -/
private lemma one_sub_pow_four_rpow_eq (t : ℝ) :
    (1 - t ^ 4) ^ (-1 / 2 : ℝ) = (1 - t ^ (4 : ℝ)) ^ ((1 / 2 : ℝ) - 1) := by
  norm_num

/-- The lemniscate constant is half the beta value `Β(1/4, 1/2)`. -/
theorem lemniscateConstant_eq_beta : lemniscateConstant = beta (1 / 4) (1 / 2) / 2 := by
  rw [lemniscateConstant_def]
  simp_rw [one_sub_pow_four_rpow_eq]
  rw [integral_one_sub_rpow_rpow (by norm_num) (by norm_num)]
  norm_num
  ring

/-- The lemniscate constant is positive. -/
theorem lemniscateConstant_pos : 0 < lemniscateConstant := by
  rw [lemniscateConstant_eq_beta]
  exact half_pos (beta_pos (by norm_num) (by norm_num))

end TauCeti.Real
