/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.Analysis.Contour.Dixon.Def
import TauCeti.Analysis.Contour.Curve.IntegralBound


/-!
For `w` outside a ball containing the curve, Dixon's Cauchy-type integral
`dixonH2 f γ a b w = ∫ t in a..b, f (γ t) / (γ t - w) * deriv γ t` is small and tends to `0` as
`‖w‖ → ∞`. The distance lower bound `‖w‖ - R ≤ ‖γ t - w‖` (for `‖γ‖ ≤ R < ‖w‖`) controls the Cauchy
kernel; the numerator `f (γ ·) * deriv γ` is then bounded either uniformly or in `L¹`:

* with a uniform bound `M` on the integrand, `‖dixonH2 f γ a b w‖ ≤ M / (‖w‖ - R) · |b - a|`;
* using only interval-integrability of the weight (rewrite the integrand as
  `(γ t - w)⁻¹ * (f (γ t) * deriv γ t)`),
  `‖dixonH2 f γ a b w‖ ≤ (∫ ‖f (γ ·) * deriv γ‖) / (‖w‖ - R)`.

The two hypotheses are incomparable — the uniform bound needs no integrability, the `L¹` bound needs
no uniform bound — so both are kept. The `L¹` form is what applies to raw curves whose derivative is
only interval-integrable.

* `TauCeti.Contour.dixonH2_norm_le` / `dixonH2_tendsto_zero` — the uniform-bound norm estimate and
  its decay at infinity.
* `TauCeti.Contour.dixonH2_norm_le_of_integrable` / `dixonH2_tendsto_zero_of_integrable` — the `L¹`
  versions, via the shared estimate `norm_integral_inv_sub_smul_le`.
* `TauCeti.Contour.dixonH2_tendsto_zero_of_continuousOn`: decay at infinity for every `f`, for a
  curve continuous on `uIcc a b`.

The decay of `dixonH2` (hence of Dixon's glued function, which agrees with it far out) is the input
to the Liouville step of Dixon's proof of the homology form of Cauchy's theorem
(`homologyCauchyTheorem`).

Adapted from `dixonH2_norm_le` and `dixonH2_tendsto_zero` in `DixonTheorem.lean` of the AINTLIB
`LeanModularForms` development, restated for a raw `γ : ℝ → ℂ` on an oriented interval (the
`|b - a|` factor is the interval length, invisible in the `[0, 1]`-parametrised original). The `L¹`
variants additionally shed the boundedness hypothesis, bounding by `∫ ‖f (γ ·) * deriv γ‖` instead.
-/

public section

open Complex MeasureTheory Set Filter

open scoped Real Interval Topology

namespace TauCeti.Contour

variable {f : ℂ → ℂ} {γ : ℝ → ℂ} {a b : ℝ}

/-- **A `C / (‖w‖ - R)` bound forces decay along `cocompact`.** If `‖F w‖ ≤ C / (‖w‖ - R)` for every
`w` with `R < ‖w‖`, then `F` tends to `0` along `cocompact ℂ`: outside a large closed ball the bound
drops below any `ε > 0`. Shared scaffolding for the uniform and `L¹` decay lemmas below. -/
private theorem tendsto_zero_cocompact_of_norm_le_div {F : ℂ → ℂ} {R C : ℝ}
    (hbound : ∀ w : ℂ, R < ‖w‖ → ‖F w‖ ≤ C / (‖w‖ - R)) :
    Tendsto F (cocompact ℂ) (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  simp only [dist_zero_right]
  filter_upwards [(isCompact_closedBall (0 : ℂ)
      (max R (R + C / ε))).compl_mem_cocompact] with w hw
  rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hw
  have hRw : R < ‖w‖ := lt_of_le_of_lt (le_max_left _ _) hw
  have hpos : 0 < ‖w‖ - R := by linarith
  calc ‖F w‖ ≤ C / (‖w‖ - R) := hbound w hRw
    _ < ε := by
        rw [div_lt_iff₀ hpos]
        have h2 : C / ε < ‖w‖ - R := by
          linarith [lt_of_le_of_lt (le_max_right _ _) hw]
        rw [div_lt_iff₀ hε] at h2
        linarith [mul_comm ε (‖w‖ - R)]

/-- **`L¹` norm bound for `dixonH2`.** When `‖w‖ > R`, `R` bounds `‖γ‖` on `Ι a b`, and the weight
`f (γ ·) * deriv γ` is interval-integrable, `dixonH2` is bounded by that weight's `L¹` norm divided
by `‖w‖ - R`. Unlike `dixonH2_norm_le` this needs no uniform bound on the integrand, so it applies
to raw curves whose derivative is only interval-integrable: rewrite the integrand as
`(γ t - w)⁻¹ • (f (γ t) * deriv γ t)` and apply `norm_integral_inv_sub_smul_le`. Only the bound on
the half-open interval `Ι a b` is needed. -/
theorem dixonH2_norm_le_of_integrable {R : ℝ} (hR : ∀ t ∈ Ι a b, ‖γ t‖ ≤ R)
    (hg : IntervalIntegrable (fun t ↦ f (γ t) * deriv γ t) volume a b) {w : ℂ} (hw : R < ‖w‖) :
    ‖dixonH2 f γ a b w‖ ≤ (∫ t in Ι a b, ‖f (γ t) * deriv γ t‖) / (‖w‖ - R) := by
  have hcongr : (∫ t in a..b, f (γ t) / (γ t - w) * deriv γ t)
      = ∫ t in a..b, (γ t - w)⁻¹ • (f (γ t) * deriv γ t) :=
    intervalIntegral.integral_congr fun t _ ↦ by rw [smul_eq_mul]; ring
  rw [dixonH2_def, hcongr]
  exact norm_integral_inv_sub_smul_le hg hR hw

/-- **`dixonH2 f γ a b` tends to `0` along `cocompact ℂ` (`L¹` form).** The `L¹` norm bound
`dixonH2_norm_le_of_integrable` is already of the form `C / (‖w‖ - R)`, so
`tendsto_zero_cocompact_of_norm_le_div` applies; the interval-integrable weight replaces the uniform
bound of `dixonH2_tendsto_zero`. -/
theorem dixonH2_tendsto_zero_of_integrable {R : ℝ} (hR : ∀ t ∈ Ι a b, ‖γ t‖ ≤ R)
    (hg : IntervalIntegrable (fun t ↦ f (γ t) * deriv γ t) volume a b) :
    Tendsto (dixonH2 f γ a b) (cocompact ℂ) (nhds 0) :=
  tendsto_zero_cocompact_of_norm_le_div fun _ hw ↦ dixonH2_norm_le_of_integrable hR hg hw

/-- **`dixonH2 f γ a b` tends to `0` along `cocompact ℂ` for a continuous curve.** For every
`f : ℂ → ℂ` and every curve `γ` continuous on `uIcc a b`, `dixonH2 f γ a b w → 0` as `w → ∞`. -/
theorem dixonH2_tendsto_zero_of_continuousOn (hγ : ContinuousOn γ (uIcc a b)) :
    Tendsto (dixonH2 f γ a b) (cocompact ℂ) (nhds 0) := by
  -- With an interval-integrable weight `f (γ ·) * deriv γ` this is the `L¹` decay bound. Otherwise
  -- the Cauchy integrand is not integrable at any `w` off the curve, so `dixonH2 f γ a b w = 0`
  -- at every `w` of large norm.
  obtain ⟨R, hR⟩ := isCompact_uIcc.exists_bound_of_continuousOn hγ
  by_cases hg : IntervalIntegrable (fun t ↦ f (γ t) * deriv γ t) volume a b
  · exact dixonH2_tendsto_zero_of_integrable (fun t ht ↦ hR t (uIoc_subset_uIcc ht)) hg
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(isCompact_closedBall (0 : ℂ) R).compl_mem_cocompact] with w hw
  have hoff : ∀ t ∈ uIcc a b, γ t - w ≠ 0 := fun t ht h ↦
    hw (mem_closedBall_zero_iff.mpr (sub_eq_zero.mp h ▸ hR t ht))
  -- Multiplying the Cauchy integrand by the continuous factor `γ t - w` recovers the weight.
  refine ((dixonH2_def f γ a b w).trans (intervalIntegral.integral_undef fun hint ↦ hg
    (intervalIntegrable_mul_deriv_of_pow_sub_mul_eq (n := 1) (w := w) hγ hint fun t ht ↦ ?_))).symm
  field_simp [hoff t (uIoc_subset_uIcc ht)]

end TauCeti.Contour
