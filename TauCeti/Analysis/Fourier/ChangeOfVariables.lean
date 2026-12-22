/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Algebra.Group.Indicator
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Group.AddChar
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
import TauCeti.MeasureTheory.Integral.Bochner.Affine
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Backport.Patch.Mathlib.Topology.Algebra.Module.Equiv.Prod
public import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
Precomposing a function by a continuous real linear automorphism rescales its Fourier transform
by the inverse absolute determinant and precomposes it by the adjoint of the inverse. This is the
change of coordinates needed to transport Fourier identities from the standard integer lattice
to an arbitrary full lattice. For a dilation `x ↦ c • x` it reads
`𝓕 (f (c • ·)) y = |c ^ n|⁻¹ • 𝓕 f (c⁻¹ • y)` in dimension `n`, for every real `c`. Hence, for
`c ≠ 0`, dilating a function by `c` does not change the `L¹` norm of its inverse Fourier transform
and multiplies the moment `∫ ‖y‖ ^ s ‖𝓕⁻ f y‖` of order `s` of that inverse Fourier transform by
`|c| ^ s`, while for `R > 0` replacing `g` by `g (R⁻¹ • ·)` multiplies the `Lʳ` norm of its inverse
Fourier transform by `R ^ (n - n / r)`.

The Jacobian factor comes from the linear change of variables
`MeasureTheory.Measure.integral_comp_linearMap`. The formulas use the total Bochner
integral, so no integrability hypothesis is necessary. They apply to functions with values in any
complex normed space, including Schwartz functions by coercion.

For Mathlib's transform `VectorFourier.fourierIntegral e μ L` with an arbitrary character `e` and
pairing `L`, rescaling the measure by `c` rescales the transform by `c`, and so the double
transform by `c ^ 2`. Over `ℝ`, replacing the pairing by `(x, y) ↦ L (A x) y` for a linear
automorphism `A` multiplies the transform by `|det A|⁻¹`.

* `ContinuousLinearEquiv.fourier_comp`: change of variables for the Fourier transform.
* `ContinuousLinearEquiv.fourierInv_comp`: the corresponding inverse-transform formula.
* `TauCeti.fourier_comp_smul`, `TauCeti.fourierInv_comp_smul`: the dilation formulas.
* `TauCeti.support_fourier_comp_smul`: for `c ≠ 0`, dilating a function by `c` dilates the
  support of its Fourier transform by `c`.
* `TauCeti.integral_norm_rpow_mul_norm_fourierInv_comp_smul`,
  `TauCeti.integral_norm_pow_mul_norm_fourierInv_comp_smul`: for `c ≠ 0`, dilation by `c`
  multiplies the moment of order `s` of the inverse Fourier transform by `|c| ^ s`, for real `s`
  and for natural `s = k`.
* `TauCeti.integral_norm_fourierInv_comp_smul`: dilation by `c ≠ 0` preserves the `L¹` norm of the
  inverse Fourier transform.
* `TauCeti.eLpNorm_fourierInv_comp_inv_smul`: for `R > 0`, replacing `g` by `g (R⁻¹ • ·)`
  multiplies the `Lʳ` norm of the inverse Fourier transform by `R ^ (n - n / r)`.
* `TauCeti.fourier_comp_sub_const`, `TauCeti.fourierInv_comp_sub_const`,
  `TauCeti.support_fourier_comp_sub_const`: translating a function by `a` multiplies its Fourier
  transform by the character `𝐞 (-⟪a, ·⟫)`, and its inverse Fourier transform by `𝐞 ⟪a, ·⟫`, so
  the support of the Fourier transform does not change.
* `TauCeti.integral_norm_fourierInv_comp_sub_const`: translation preserves the `L¹` norm of the
  inverse Fourier transform.
* `TauCeti.fourier_fourierChar_smul`: modulation by the character `𝐞 ⟪·, c⟫` translates the
  Fourier transform by `c`.
* `TauCeti.fourier_smul_const`: the Fourier transform of `f · • v` is `𝓕 f · • v`.
* `Real.conj_fourier_apply`, `Real.conj_fourierInv_apply`: conjugating the Fourier transform of
  `v` gives the Fourier transform of `ξ ↦ conj (v (-ξ))`.
* `Real.fourier_star_apply`: the Fourier transform of `star v` at `x` is the conjugate of that of
  `v` at `-x`.
* `TauCeti.exp_inner_mul_I_eq_fourierChar`: the exponential `exp(i ⟪y, ξ⟫)` is the Fourier
  character at the frequency `ξ / 2π`.
* `VectorFourier.fourierIntegral_smul_measure`,
  `VectorFourier.fourierIntegral_fourierIntegral_smul_measure`: rescaling the measures by `c`
  multiplies the transform by `c` and the double transform by `c ^ 2`.
* `VectorFourier.fourierIntegral_comp_linearEquiv`: the transform for the pairing
  `(x, y) ↦ L (A x) y` is `|det A|⁻¹` times the transform of `f ∘ A⁻¹` for `L`.
* `VectorFourier.fourierIntegral_eq_fourierIntegral_flip`: if `L (τ x) y = L y x`, the transform
  for `L` at `z` is the transform for `L.flip` at `τ z`.
-/

public section

open MeasureTheory Module
open scoped ENNReal FourierTransform RealInnerProductSpace Real Pointwise

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Fourier change of variables under a real linear automorphism. The frequency transforms by
the adjoint of the inverse, and the scalar is the inverse absolute determinant. -/
theorem _root_.ContinuousLinearEquiv.fourier_comp (A : E ≃L[ℝ] E) (f : E → F) (y : E) :
    𝓕 (f ∘ A) y = |A.toLinearEquiv.toLinearMap.det|⁻¹ •
      𝓕 f (ContinuousLinearMap.adjoint (A.symm : E →L[ℝ] E) y) := by
  have hinner (x : E) :
      ⟪A x, ContinuousLinearMap.adjoint (A.symm : E →L[ℝ] E) y⟫ = ⟪x, y⟫ := by
    simp [ContinuousLinearMap.adjoint_inner_right]
  simp only [Real.fourier_eq, Function.comp_apply]
  simp_rw [← hinner]
  have h := Measure.integral_comp_linearMap volume
    (fun x ↦ 𝐞 (-⟪x, ContinuousLinearMap.adjoint (A.symm : E →L[ℝ] E) y⟫) • f x)
    A.toLinearEquiv.toLinearMap
  simpa only [LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv] using h

/-! ### Translation -/

/-! ### Translation in frequency -/

/-! ### Complex conjugation -/

end TauCeti

/-! ### Rescaling the measure and changing the pairing -/

namespace VectorFourier

open scoped NNReal

section General

variable {𝕜 : Type*} [CommRing 𝕜] {V W U : Type*} [AddCommGroup V] [Module 𝕜 V]
  [MeasurableSpace V] [AddCommGroup W] [Module 𝕜 W] [AddCommGroup U] [Module 𝕜 U]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

end General

variable {V W E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [AddCommGroup W] [Module ℝ W] [NormedAddCommGroup E]
  [NormedSpace ℂ E]

end VectorFourier
