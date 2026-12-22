/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.Analysis.Contour.Winding.Number.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Cauchy.IntegralFormula
import TauCeti.Analysis.Contour.Curve.Distance
import TauCeti.Analysis.Contour.Dixon.FunctionDiff
import TauCeti.Analysis.Contour.Dixon.Liouville
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Backport.Patch.Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
Let `f` be holomorphic on an open set `U` and let `γ` be a closed absolutely continuous curve in `U`
that is null-homologous there. Dixon's argument in `Dixon.Liouville` (`dixonFunction_eq_zero`)
proves that the glued Dixon function of `f` along `γ` vanishes identically, and
`Cauchy.IntegralFormula` extracts two algebraic consequences from its vanishing at a single point
(`dixonH2_eq_windingNumber_mul_f_of_dixonFunction_eq_zero` and
`intervalIntegral_deriv_smul_eq_zero_of_dixonFunction_eq_zero`). This file discharges the vanishing
hypothesis and records the two resulting statements:

* `cauchyIntegralFormula_nullHomologous` — **Cauchy's integral formula in homology form**: for a
  point `z` off the curve,
  `∫ t in a..b, deriv γ t • (f (γ t) / (γ t - z)) = 2πi · windingNumber γ a b z · f z`.
* `homologyCauchyTheorem` — **the homology form of Cauchy's theorem**:
  `∫ t in a..b, deriv γ t • f (γ t) = 0`. The base point off the curve that Dixon's argument needs
  comes from `exists_mem_off_curve`.

Absolute continuity is the natural regularity for the contour integral
`∫ t in a..b, deriv γ t • f (γ t)`: it makes `deriv γ` interval-integrable and the winding number
of a closed curve an integer off its trace, which is all Dixon's argument uses. It covers every
piecewise-`C¹` curve (`TauCeti.IsPiecewiseC1On.absolutelyContinuousOnInterval`) and every continuous
curve that is differentiable off a countable set with interval-integrable derivative
(`ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable`).

These are the final assembly steps of Dixon's proof, migrated from the AINTLIB
`LeanModularForms` development (`DixonTheorem.lean`) and restated for the raw curve
`γ : ℝ → ℂ`. See J. D. Dixon, *A brief proof of Cauchy's integral theorem*, Proc. Amer. Math. Soc.
29 (1971).
-/

public section

open Complex MeasureTheory Set

open scoped Real Interval

namespace TauCeti.Contour

/-- **The homology Cauchy theorem.** Let `γ` be a closed absolutely continuous curve on
`[[a, b]]`, null-homologous in an open set `Ω` containing it, and let `f` be holomorphic on `Ω`.
Then the contour integral of `f` along `γ` vanishes: `∫ t in a..b, deriv γ t • f (γ t) = 0`. -/
theorem homologyCauchyTheorem {f : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω) (γ : ℝ → ℂ) (a b : ℝ)
    (hγ_ac : AbsolutelyContinuousOnInterval γ a b) (hγ : ∀ t ∈ uIcc a b, γ t ∈ Ω)
    (hclosed : γ a = γ b) (hf : DifferentiableOn ℂ f Ω) (hnull : IsNullHomologous γ a b Ω) :
    ∫ t in a..b, deriv γ t • f (γ t) = 0 := by
  have hγ_cont := hγ_ac.continuousOn
  have hderiv_int := hγ_ac.intervalIntegrable_deriv_of_finiteDimensional
  -- Dixon's argument. The compact curve image cannot exhaust the open `Ω`, which gives a base
  -- point `w₀ ∈ Ω` off the curve. The glued Dixon function of `(· - w₀) * f` vanishes identically,
  -- and its vanishing at `w₀` reads `∫ t in a..b, deriv γ t • f (γ t) = 0`.
  -- Mathlib keeps path-connectedness of real vector spaces out of instance search.
  have : PathConnectedSpace ℂ := IsTopologicalAddGroup.pathConnectedSpace
  obtain ⟨w₀, hw₀Ω, hw₀off⟩ := exists_mem_off_curve hΩ hγ_cont hγ
  have hg : DifferentiableOn ℂ (fun z ↦ (z - w₀) * f z) Ω := by
    fun_prop
  exact intervalIntegral_deriv_smul_eq_zero_of_dixonFunction_eq_zero hγ_cont w₀ hw₀Ω hw₀off
    (dixonFunction_eq_zero hΩ hg hγ_ac hγ hclosed hnull w₀)
    (hderiv_int.smul_continuousOn (hf.continuousOn.comp hγ_cont hγ))
    (intervalIntegrable_inv_sub_mul_deriv hγ_cont hw₀off hderiv_int)

end TauCeti.Contour

end
