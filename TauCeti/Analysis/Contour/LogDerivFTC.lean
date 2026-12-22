/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import TauCeti.Analysis.Contour.Winding.Number.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Log
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Backport.Patch.Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
For a function `f : ℝ → ℂ` continuous on `[a, b]`, differentiable off a countable set `P`, and
staying in `Complex.slitPlane` on `[a, b]`, the principal `Complex.log ∘ f` is a single-valued
antiderivative of the logarithmic-derivative integrand `f' t / f t`, so

`∫ t in a..b, f' t / f t = Complex.log (f b) - Complex.log (f a)`.

Specializing to `f t = (γ t - w) / (γ a - w)` for a curve `γ` avoiding `w` gives the contour form
used downstream, `∫ t in a..b, γ' t / (γ t - w) = Complex.log ((γ b - w) / (γ a - w))`, where the
normalization by `γ a - w` is what keeps the ratio in the slit plane and makes the value at the
basepoint `a` equal to `Complex.log 1 = 0`. The exceptional set `P` accommodates the finitely many
breakpoints of a piecewise-`C¹` contour, and the oriented interval `[a, b]` needs no `a ≤ b`
assumption.

The same principle holds along a curve. For an absolutely continuous curve `γ` and a function `h`
that is analytic along it with values in `Complex.slitPlane`, `Complex.log ∘ h` is a single-valued
primitive of `logDeriv h` near the curve, so the argument-principle integral
`∫ t in a..b, deriv γ t • logDeriv h (γ t)` vanishes when `γ` is closed. This is the counterpart
along a curve of `circleIntegral.integral_eq_zero_of_hasDerivWithinAt`, which is stated for
circles. It rests on the fundamental theorem of calculus along an absolutely continuous contour
(`AbsolutelyContinuousOnInterval.integral_deriv_smul_deriv_comp_eq_zero_of_closed`), not on the
countable exceptional set above.

That same integrand is what the winding number of the *image* curve computes: if `h` is analytic
and zero-free along `γ`, then `h ∘ γ` misses the origin and its index integral
`(2πi)⁻¹ ∮_{h ∘ γ} dw / w` is, after the substitution `w = h z`, exactly
`(2πi)⁻¹ ∫_a^b γ' • (logDeriv h ∘ γ)`. Formally the substitution is the chain rule
`(h ∘ γ)' = γ' · h'(γ)`, available wherever `γ` is differentiable and so almost everywhere, which
is all an integral sees. This bridge is what turns every logarithmic-derivative integral identity —
the argument principle above all — into a statement about how often an image curve winds.

* `TauCeti.Contour.intervalIntegrable_deriv_div_and_integral_deriv_div_eq_log_sub_log_of_im_nonneg`
  and `intervalIntegrable_deriv_div_and_integral_deriv_div_eq_log_neg_sub_log_neg_of_im_nonpos` —
  the boundary-tolerant comparison FTCs: the logarithmic integral of `g` is integrable and
  evaluates to an endpoint-log difference through a comparison `h` that is continuous on the
  closed interval, differentiable on the open one off a countable set, has integrable logarithmic
  integrand, is confined to a closed half-plane, is nonvanishing at the two endpoints and
  slit-plane-valued strictly between them, and agrees with `g` both on the open interval and at
  each endpoint — so endpoint values may sit on the negative-real boundary.
* `intervalIntegrable_deriv_div_and_integral_deriv_div_eq_log_sub_log_of_mem_slitPlane` (in
  `TauCeti.Contour`, unqualified here only to stay inside the line limit)
  — the third member of that family, for a comparison confined to the slit plane on the whole
  closed interval rather than held off the cut by a half-plane condition. Its conclusion could be
  reached inline from `integral_deriv_div_eq_log_sub_log` plus `IntervalIntegrable.congr_uIoo` and
  `intervalIntegral.integral_congr_uIoo`, but that transport is performed at nine call sites
  across the winding developments, so it is factored here.
* the `_of_le` forms of the slit-plane and upper comparisons — the ordered-interval versions
  callers usually have: `a ≤ b`, hypotheses read on `Set.Icc a b` and `Set.Ioo a b` rather than
  through `min` and `max`, and integrability derived from a continuous derivative.
* `TauCeti.Contour.integral_index_eq_log_sub_log` — the winding-integral integrand
  `(γ t - s)⁻¹ * deriv γ t` of a curve agreeing with a slit-plane comparison curve integrates to a
  difference of principal logarithms.
* `TauCeti.Contour.integral_deriv_div_eq_log_sub_log` — the slit-plane logarithmic-derivative FTC in
  general `f' / f` form.
* `AbsolutelyContinuousOnInterval.integral_inv_sub_mul_deriv_eq_log` — the contour form along an
  absolutely continuous slit-plane arc, with the winding integrand `(γ t - w)⁻¹ * deriv γ t`: the
  per-segment step for evaluating the winding-number integral as a sum of `Complex.log` argument
  increments.
* `AbsolutelyContinuousOnInterval.intervalIntegrable_deriv_smul_logDeriv` — interval-integrability
  of the argument-principle integrand `deriv γ • (logDeriv h ∘ γ)` along an absolutely continuous
  curve on which `h` is analytic and zero-free.
* `AbsolutelyContinuousOnInterval.integral_deriv_smul_logDeriv_eq_zero_of_mem_slitPlane` — that
  integral vanishes along a closed absolutely continuous curve on which `h` is analytic and
  slit-plane-valued.
* `AbsolutelyContinuousOnInterval.windingNumber_comp_eq_integral_logDeriv` — the bridge to the
  image curve: for `h` analytic and zero-free along an absolutely continuous curve `γ`, the winding
  number of `h ∘ γ` about the origin is `(2πi)⁻¹ ∫_a^b γ' • (logDeriv h ∘ γ)`.

Adapted from `segment_log_FTC` in `WindingInteger.lean` of the AINTLIB `LeanModularForms`
development, split from the argument-lift PR (#759) as an independent contour prerequisite.
The boundary-tolerant comparison forms port the corner FTC pieces of AINTLIB's
valence-formula winding-weight development
(`ForMathlib/ValenceFormula/WindingWeights/I.lean`, `Rho.lean`, `RhoPlusOne.lean`)
onto the current Mathlib pin.
-/

public section

open Complex MeasureTheory Set intervalIntegral

open scoped Interval

namespace TauCeti.Contour

/-- **Logarithmic-derivative FTC on the slit plane.** For `f` continuous on `[a, b]`, differentiable
off a countable set `P`, taking values in `Complex.slitPlane` throughout `[a, b]`, and with `f' / f`
interval-integrable, the integral of `f' t / f t` over `a..b` telescopes through the single-valued
branch `Complex.log ∘ f`:
`∫ t in a..b, f' t / f t = Complex.log (f b) - Complex.log (f a)`. -/
theorem integral_deriv_div_eq_log_sub_log {f f' : ℝ → ℂ} {a b : ℝ} {P : Set ℝ}
    (hP : P.Countable) (hf_cont : ContinuousOn f (uIcc a b))
    (hf_diff : ∀ t ∈ Ioo (min a b) (max a b) \ P, HasDerivAt f (f' t) t)
    (h_slit : ∀ t ∈ uIcc a b, f t ∈ slitPlane)
    (h_int : IntervalIntegrable (fun t ↦ f' t / f t) volume a b) :
    ∫ t in a..b, f' t / f t = Complex.log (f b) - Complex.log (f a) :=
  integral_eq_of_hasDerivAt_off_countable (fun t ↦ Complex.log (f t)) (fun t ↦ f' t / f t) hP
    (hf_cont.clog h_slit)
    (fun t ht ↦ (hf_diff t ht).clog_real (h_slit t (Ioo_subset_Icc_self ht.1))) h_int

section BoundaryTolerant

open MeasureTheory

variable {g h : ℝ → ℂ} {a b : ℝ}

end BoundaryTolerant

end TauCeti.Contour
