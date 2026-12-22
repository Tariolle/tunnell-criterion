/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Topology.Algebra.ContinuousAffineMap
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Algebra.Order.Module.PositiveLinearMap
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Basic.Real.Sign
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.MeasureTheory.Group.Measure
import Mathlib.Analysis.RCLike.Basic
import Mathlib.RingTheory.Norm.Basic
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.FieldTheory.Galois.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Backport.Patch.Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Backport.Patch.Mathlib.Topology.Algebra.Module.Equiv.Prod
public import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
In a finite-dimensional real normed space, the real measure of a positive-radius ball is its radius
raised to the dimension times the real measure of the unit ball, independently of its centre;
equivalently, `n / r` times the measure of the ball of radius `r` is `n rⁿ⁻¹` times the measure of
the unit ball, where `n` is the dimension, and this is the derivative in `r` of the measure of the
ball. It agrees with the measure of the closed ball, which
therefore differs from the open ball by a null set. A set inside a closed ball with the measure of a
ball of the same radius likewise agrees with it up to a null set. In a nontrivial space, concentric
balls are ordered by measure as by radius, so the points `x` whose centered ball of radius `‖x‖` has
measure below `m` form a set of measure `m`. The ratio of the measures of two closed balls is
controlled by the ratio of their radii raised to the dimension, also for the restriction of the
measure to a set of positive density in the balls, the closed and open shells between concentric
balls have measure the difference of the powers of the radii, and the part of a ball outside a
translate of itself is controlled by the distance between the centres. The measure of an affine
image `y + r • S` relative to a ball of radius `r` is that of `S` relative to the unit ball, and a
homothety of ratio `r ≠ 0` pushes the measure forward to its multiple by `|r|⁻ⁿ`, and an
invertible affine map `x ↦ c + A x` pushes it to its multiple by `|det A|⁻¹`. Comparing the
measure of the image of the closed unit ball under a linear endomorphism `f` with that of the
closed ball of radius `‖f‖` bounds `|det f|` by `‖f‖` raised to the dimension; restricting scalars
to `ℝ` gives the same bound for `‖det f‖` over `ℂ`, or any `RCLike` field, and applying this bound
to a left inverse `g` of `f` bounds `‖det f‖` below by `(‖g‖ ^ n)⁻¹`.

A function bounded by `K s ^ μ` on the closed ball of radius `s r` about the origin and vanishing
off it has `∫ ‖f‖ ≤ K rⁿ |B(0, 1)| s ^ (μ + n)`, since that ball has measure `(s r)ⁿ |B(0, 1)|`.

For a continuous linear equivalence `L` and a scale `t`, the rescaled coordinate
`t⁻¹ • L (y - x)` turns integrals of functions of it into integrals over the target scaled by
`tⁿ / ρ`, when `L` carries the measure to `ρ⁻¹` times a Haar measure of the target. In positive
dimension `n`, rescaling a set of positive finite measure by the inverse `n`-th root of its measure
gives a set of measure one.

* `MeasureTheory.Measure.addHaar_real_ball_of_pos`: the real measure of a positive-radius ball.
* `MeasureTheory.Measure.addHaar_real_ball`: the real measure of a nonnegative-radius ball in a
  nontrivial space.
* `MeasureTheory.Measure.addHaar_real_ball_div_addHaar_real_ball`: the ratio of the real measures
  of two balls is the ratio of their radii raised to the dimension.
* `MeasureTheory.Measure.setAverage_ball_le_div_pow_mul_setAverage_ball`,
  `MeasureTheory.Measure.rpow_setAverage_ball_le_div_pow_rpow_mul`: the average of a nonnegative
  function over a ball `B(x, r) ⊆ B(y, s)` is at most `(s / r)ⁿ` times its average over `B(y, s)`,
  and the same holds for nonnegative powers of both sides.
* `MeasureTheory.Measure.addHaar_real_ball_rpow`: `μ (ball x r) ^ e = r ^ (n e) μ (ball 0 1) ^ e` in
  dimension `n`.
* `MeasureTheory.Measure.addHaar_real_ball_div_rpow_le` and
  `MeasureTheory.Measure.addHaar_ball_div_rpow_le`: `μ (ball y (R / κ)) ^ e ≤ κⁿ μ (ball x R) ^ e`
  for `κ ≥ 1` and `e ≥ -1` in dimension `n`.
* `MeasureTheory.Measure.addHaar_real_ball_half_rpow_le`:
  `μ (ball x (R / 2)) ^ e ≤ 2ⁿ μ (ball x R) ^ e` for `e ≥ -1` in dimension `n`.
* `MeasureTheory.Measure.addHaar_ball_rpow_le_of_half_le`: its extended form
  `μ (ball x ρ) ^ e ≤ 2ⁿ μ (ball x R) ^ e` for `R / 2 ≤ ρ` and `-1 ≤ e ≤ 0`.
* `MeasureTheory.Measure.finrank_div_mul_addHaar_real_ball`:
  `(n / r) μ (ball x r) = n rⁿ⁻¹ μ (ball 0 1)` in dimension `n`.
* `MeasureTheory.Measure.hasDerivAt_measureReal_ball`: `ρ ↦ μ (ball x ρ)` has derivative
  `n rⁿ⁻¹ μ (ball 0 1)` at every `r > 0`.
* `MeasureTheory.Measure.addHaar_real_ball_mul_diam_ball_pow_div_le`:
  `μ (ball 0 1) (diam (ball x r))ⁿ⁺¹ / μ (ball x r) ≤ 2ⁿ⁺¹ r` in dimension `n`.
* `MeasureTheory.Measure.addHaar_real_ball_rpow_mul_diam_ball_pow_div_le`:
  `μ (ball 0 1) ^ (1 - 1/n) (diam (ball x r))ⁿ / μ (ball x r) ≤ 2ⁿ μ (ball 0 1) ^ (-1/n)` in
  dimension `n`.
* `MeasureTheory.Measure.addHaar_closedBall_ae_eq_ball`: closed and open balls agree up to a null
  set in a nontrivial space.
* `MeasureTheory.Measure.addHaar_closedBall_ae_eq_ball_of_ne_zero`: the same agreement at nonzero
  radius, including trivial spaces.
* `MeasureTheory.Measure.addHaar_compl_eq_top_of_isBounded`: the complement of a bounded set has
  infinite measure in a nontrivial space.
* `MeasureTheory.Measure.restrict_closedBall_eq_restrict_ball`,
  `MeasureTheory.Measure.restrict_closedBall_eq_restrict_ball_of_ne_zero`: restricting to a closed
  ball or to the open ball of the same radius gives the same measure.
* `MeasureTheory.Measure.restrict_restrict_closedBall_eq_restrict_ball_inter`: for the
  restriction to a set `Ω`, restricting further to a closed ball is restricting to the
  intersection of `Ω` with the open ball.
* `MeasureTheory.Measure.mul_measureReal_ball_le_measureReal_ball_inter`: a lower density bound
  for a set in a closed ball passes to the open ball of the same radius.
* `MeasureTheory.Measure.ae_eq_closedBall_of_subset_of_measure_eq`: a set inside a closed ball,
  with the measure of a closed ball of the same radius, agrees with the containing closed ball up
  to a null set.
* `MeasureTheory.Measure.addHaar_ball_lt_addHaar_ball_iff`: concentric balls are ordered by
  measure as by radius.
* `MeasureTheory.Measure.exists_nonneg_addHaar_ball_eq`: every finite nonnegative value is the
  measure of a centered ball in a nontrivial space.
* `MeasureTheory.Measure.setOf_addHaar_ball_norm_lt_addHaar_ball`: the points whose centered
  norm-radius ball has measure below that of the radius-`r` ball form exactly the radius-`r` ball.
* `MeasureTheory.Measure.addHaar_setOf_addHaar_ball_norm_lt`: in a nontrivial space, the set where
  the centered ball has measure below `m` has measure `m`.
* `MeasureTheory.Measure.addHaar_real_closedBall_div_le`: a closed ball of radius `R ≤ c r` has
  at most `cⁿ` times the measure of a closed ball of radius `r`.
* `MeasureTheory.Measure.addHaar_real_restrict_closedBall_div_le`,
  `MeasureTheory.Measure.ofReal_mul_rpow_mul_le_addHaar_restrict_closedBall`: for the restriction
  of the measure to a set `s` with density at least `c > 0` in a closed ball, the ratio of the
  measures of nearby balls is at most `2ⁿ / c`, and the measure of a ball of radius `r` is at
  least `c rⁿ` times that of the unit ball.
* `MeasureTheory.Measure.addHaar_real_closedBall_mul_eq_pow_mul_addHaar_real_ball`: the closed ball
  of radius `c r` has `cⁿ` times the measure of the open ball of radius `r`.
* `MeasureTheory.Measure.addHaar_real_closedBall_sdiff_ball`: the shell between the open ball of
  radius `r > 0` and the concentric closed ball of radius `s ≥ r` has measure `(sⁿ - rⁿ)` times
  that of the unit ball.
* `MeasureTheory.Measure.addHaar_real_ball_sdiff_closedBall`: the open annulus between the closed
  ball of radius `r ≥ 0` and the concentric open ball of radius `s ≥ r` has measure `(sⁿ - rⁿ)`
  times that of the unit ball.
* `MeasureTheory.Measure.addHaar_real_ball_sdiff_ball_le`: the part of a ball outside a ball of the
  same radius `s` whose centre is at distance `d` is no larger than a spherical shell of radii `s`
  and `s + d`.
* `MeasureTheory.Measure.addHaar_image_add_smul_div_addHaar_closedBall`: the measure of
  `y + r • S` relative to a closed ball of radius `r > 0` is the measure of `S` relative to the
  unit ball.
* `MeasureTheory.Measure.map_addHaar_homothety`: a homothety of nonzero ratio `r` pushes an
  additive Haar measure to its multiple by `|r ^ n|⁻¹`.
* `MeasureTheory.Measure.map_affine_addHaar_eq_smul`: an invertible affine map `x ↦ c + A x` pushes
  an additive Haar measure to its multiple by `|det A|⁻¹`.
* `MeasureTheory.lintegral_comp_linearMap`: for an invertible real linear map `f : E →ₗ[ℝ] E`,
  `∫⁻ x, g (f x) ∂μ = ENNReal.ofReal |(LinearMap.det f)⁻¹| * ∫⁻ x, g x ∂μ`.
* `MeasureTheory.Measure.eLpNorm_ball_le_mul_rpow`: Hölder's inequality on a ball, with the volume
  of a ball of radius `R > 0` written through that of the unit ball (for `R ≤ 0` the ball is
  empty).
* `MeasureTheory.Measure.rpow_neg_mul_toReal_eLpNorm_ball_le`: the same in scale-invariant form,
  `R^(-n/p₀) ‖f‖_{L^{p₀}(B(x₀, R))} ≤ |B(0, 1)|^(1/p₀ - 1/p) R^(-n/p) ‖f‖_{L^p(B(x₀, R))}`.
* `MeasureTheory.Measure.rpow_neg_mul_toReal_eLpNorm_ball_le_of_ae_norm_le`: a function bounded by
  `B` almost everywhere on `B(x₀, R)` has `R^(-n/p) ‖f‖_{L^p(B(x₀, R))} ≤ |B(0, 1)|^(1/p) B`.
* `MeasureTheory.MemLp.setIntegral_ball_norm_sq_le_eLpNorm_sq_mul_rpow`: Hölder's inequality
  bounding the integral of `‖g‖²` over a ball `B(x, r) ⊆ t` by
  `‖g‖²_{L^q(t)} |B(0, 1)|^{1 - 2/q} r^{n (1 - 2/q)}` in dimension `n`, `2 ≤ q`.
* `ContinuousAffineMap.measurePreserving_of_abs_det_eq_one`: a continuous affine self-map whose
  linear part has `|det| = 1` preserves an additive Haar measure.
* `ContinuousLinearEquiv.measurePreserving_map_symm`: a continuous linear equivalence `e` carries
  `μ.map e.symm` to `μ`.
* `ContinuousLinearEquiv.quasiMeasurePreserving_restrict`: a continuous linear automorphism mapping
  `s` into `t` is quasi measure preserving between the restrictions of an additive Haar measure to
  `s` and to `t`.
* `LinearIsometryEquiv.measurePreserving_addHaar`, `LinearIsometryEquiv.map_addHaar`: a linear
  isometry self-equivalence of a finite-dimensional real normed space preserves every additive Haar
  measure.
* `AffineIsometryEquiv.measurePreserving_addHaar`: so does an affine isometry self-equivalence.
* `ContinuousLinearMap.abs_det_le_opNorm_pow`: `|det f| ≤ ‖f‖ ^ n` in dimension `n`.
* `ContinuousLinearMap.norm_det_le_opNorm_pow`: `‖det f‖ ≤ ‖f‖ ^ n` in dimension `n` over an
  `RCLike` field.
* `ContinuousLinearMap.inv_pow_le_norm_det_of_comp_eq_id`,
  `ContinuousLinearMap.inv_pow_le_abs_det_of_comp_eq_id`: if `g ∘L f = id` and `‖g‖ ≤ L`, then
  `(L ^ n)⁻¹ ≤ ‖det f‖`.
* `DifferentiableAt.inv_pow_le_norm_det_fderiv_of_comp_eventuallyEq_id`,
  `DifferentiableAt.inv_pow_le_abs_det_fderiv_of_comp_eventuallyEq_id`: the corresponding Jacobian
  lower bound for maps satisfying `g ∘ f =ᶠ[𝓝 x] id`.
* `MeasureTheory.Measure.finiteDimensional_of_isCompact_measure_ne_zero`: a compact set of
  nonzero measure for a left-invariant measure finite on compact sets forces a normed space over a
  complete nontrivially normed field to be finite-dimensional.
* `TauCeti.integral_norm_le_mul_rpow_add_of_eq_zero_off_closedBall`: a function bounded by
  `K s ^ μ` on the closed ball of radius `s r` about the origin and vanishing off it has
  `∫ ‖f‖ ≤ K rⁿ |B(0, 1)| s ^ (μ + n)` in dimension `n`.
* `TauCeti.integral_comp_rescale_eq`: integrals of functions of the rescaled coordinate are the
  target integrals scaled by `tⁿ / ρ`.
* `TauCeti.addHaar_inv_measureReal_rpow_smul_eq_one`: rescaling a set `s` of positive finite
  measure by `(μ.real s ^ (n : ℝ)⁻¹)⁻¹` gives measure one in positive dimension `n`.
-/

public section

open MeasureTheory MeasureTheory.Measure Metric Module TauCeti

namespace MeasureTheory.Measure

/-- **Image of an additive Haar measure under an invertible affine map.** The image of `μ` under
`x ↦ c + A x` is `μ` scaled by the reciprocal absolute determinant `|det A|⁻¹`. -/
theorem map_affine_addHaar_eq_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (A : E ≃L[ℝ] E) (c : E) :
    μ.map (fun x => c + A x) =
      ENNReal.ofReal |(LinearMap.det (A : E →ₗ[ℝ] E))⁻¹| • μ := by
  have hdet : LinearMap.det (A : E →ₗ[ℝ] E) ≠ 0 := ((A : E ≃ₗ[ℝ] E).isUnit_det').ne_zero
  have hmapA : μ.map A = ENNReal.ofReal |(LinearMap.det (A : E →ₗ[ℝ] E))⁻¹| • μ :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar μ hdet
  calc
    μ.map (fun x ↦ c + A x) = (μ.map A).map (fun y : E ↦ c + y) :=
      (Measure.map_map (by fun_prop) (by fun_prop)).symm
    _ = (ENNReal.ofReal |(LinearMap.det (A : E →ₗ[ℝ] E))⁻¹| • μ).map (fun y : E ↦ c + y) := by
      rw [hmapA]
    _ = ENNReal.ofReal |(LinearMap.det (A : E →ₗ[ℝ] E))⁻¹| • μ := by
      rw [Measure.map_smul _ ((by fun_prop : Measurable fun y : E ↦ c + y).aemeasurable),
        map_add_left_eq_self]

end MeasureTheory.Measure

namespace ContinuousLinearMap

end ContinuousLinearMap

namespace ContinuousAffineMap

end ContinuousAffineMap

namespace ContinuousLinearEquiv

end ContinuousLinearEquiv

namespace LinearIsometryEquiv

end LinearIsometryEquiv

namespace AffineIsometryEquiv

end AffineIsometryEquiv

namespace MeasureTheory.Measure

section Fubini

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MeasurableSpace F] [BorelSpace F] (ν : Measure F) [IsAddHaarMeasure ν]
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace G] [BorelSpace G]

end Fubini

end MeasureTheory.Measure

namespace MeasureTheory

end MeasureTheory

namespace TauCeti

section Rescale

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

end Rescale

end TauCeti

end
