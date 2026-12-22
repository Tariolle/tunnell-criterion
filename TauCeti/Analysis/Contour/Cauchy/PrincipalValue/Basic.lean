/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Order.Filter.Map
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Contour.Curve.Distance
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Backport.Patch.Mathlib.Topology.Algebra.Module.Equiv.Prod
public import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
For a curve `γ : ℝ → ℂ` on `[a, b]`, an integrand `f : ℂ → ℂ`, and a point `z₀ ∈ ℂ`, this file
defines the **Cauchy principal value** of the contour integral `∮_γ f` *excising a symmetric
`ε`-ball about `z₀`*: the limit as `ε → 0⁺` of the truncated integral
`∫_a^b 𝟙[‖γ t − z₀‖ > ε] · f (γ t) · γ'(t) dt`. This is the value one must use in place of the
ordinary contour integral exactly when a singularity of `f` sits *on* the curve at `z₀`, where the
integrand is not integrable; away from `z₀` the truncation is eventually inert and the principal
value collapses to the ordinary integral (`HasCauchyPVAt.of_avoidance`).

The predicate carries **two** conditions: that the truncated integrand is (eventually) genuinely
`IntervalIntegrable`, and that the truncated integrals converge. The integrability clause is
essential: without it the `Tendsto` clause alone is met vacuously by functions whose truncations are
non-integrable, since a Bochner interval integral of a non-integrable function is `0` by convention.
This keeps the principal value honest and separate from ordinary integrability of `f` (which fails
at the on-curve singularity), never silently identifying the two.

This is the single-point companion of the `HasCauchyPV` predicate: `HasCauchyPVAt`
symmetrically excises one prescribed point `z₀`, the case that defines the generalized winding
number `n_{z₀}(γ) = (2πi)⁻¹ · PV ∮_γ dz/(z − z₀)` and that feeds the on-curve residue theory
(Hungerbühler–Wasem, arXiv:1808.00997). The naming mirrors Mathlib's `MeromorphicAt` (at a point)
versus `MeromorphicOn` (on a set).

* `HasCauchyPVAt γ a b f z₀ L` — the truncations are eventually integrable and their integrals tend
  to `L` (the primary predicate).
* `cauchyPVAt γ a b f z₀` — the value of that limit (`limUnder`-based; junk when it does not exist).
* `CauchyPVExistsAt γ a b f z₀` — the principal value exists (`∃ L, HasCauchyPVAt γ a b f z₀ L`).

* `hasCauchyPVAt_iff` — restates the predicate as its two defining clauses, so consumers can
  characterize `HasCauchyPVAt` without unfolding its hidden body; the value `cauchyPVAt` is read off
  a witness through `HasCauchyPVAt.cauchyPVAt_eq`.
* `HasCauchyPVAt.of_tendsto` — the shared `ε → 0` closing step: from a closed form `F` that the
  excised integral eventually equals, and its limit `L`, concludes `HasCauchyPVAt` at `L`.
* `intervalIntegrable_truncated_and_integral_truncated_eq_zero_of_norm_le` — where the curve
  stays within `ε` of the centre, the truncated integrand is integrable and integrates to `0`.
* `aestronglyMeasurable_truncated` and `intervalIntegrable_truncated_mul_deriv` — the two halves
  of integrability for a truncated integrand: measurability of the truncation, and domination by
  `M · ‖deriv γ‖` from a bound off the ball. `intervalIntegrable_pow_inv_mul_deriv_truncated`
  applies both to the order-`k` polar integrand `c / (z - z₀) ^ k`, and
  `intervalIntegrable_inv_sub_truncated` is its simple-pole case `c = 1`, `k = 1`.
* `ae_logDeriv_sub_eq_truncated` — where the curve stays more than `ε` from `z₀`, the truncated
  simple-pole integrand is the logarithmic derivative of `t ↦ γ t - z₀`.
* `HasCauchyPVAt.intro` — build the predicate from its two clauses; `HasCauchyPVAt.tendsto`,
  `HasCauchyPVAt.eventually_intervalIntegrable` — the clauses as named accessors;
  `HasCauchyPVAt.cauchyPVAt_eq`, `HasCauchyPVAt.unique` — the value and its uniqueness;
  `cauchyPVExistsAt_iff`, `CauchyPVExistsAt.intro`, `CauchyPVExistsAt.hasCauchyPVAt_cauchyPVAt` —
  package/unpack existence and recover the predicate at `cauchyPVAt`.
* `HasCauchyPVAt.congr_along_curve`, `cauchyPVAt_congr_along_curve` — the integrand only matters
  along `γ` on `[a, b]`;
* `HasCauchyPVAt.congr_curve_ae`, `CauchyPVExistsAt.congr_curve_ae`, `cauchyPVAt_congr_curve_ae`
  — the *curve* only matters up to null sets: the principal value is unchanged when the curves
  agree almost everywhere on the integration interval and their derivatives agree almost
  everywhere *where the curve misses `z₀`* (the truncation deletes the integrand at `z₀`);
  `HasCauchyPVAt.congr_curve`, `CauchyPVExistsAt.congr_curve`, `cauchyPVAt_congr_curve` — the
  pointwise corollaries, needing agreement only on the open interval `Set.uIoo a b`;
  `HasCauchyPVAt.zero`, `HasCauchyPVAt.const_mul`, `HasCauchyPVAt.add`, `HasCauchyPVAt.sum` (and the
  `CauchyPVExistsAt` forms) — the principal value is `ℂ`-linear in the integrand, including over
  finite sums.
* `HasCauchyPVAt.of_dist_lower_bound` — if `γ` stays a positive distance from `z₀` on `[a, b]`,
  the principal value is the ordinary integral (`cauchyPVExistsAt_of_dist_lower_bound` is the
  existence form).
* `HasCauchyPVAt.of_avoidance` — if `γ` avoids `z₀` on `[a, b]` and the integrand is integrable
  there, the principal value is the ordinary integral (`cauchyPVExistsAt_of_avoidance` is the
  existence form).
* `cauchyPVAt_eq_integral_of_avoidance` — under continuity and avoidance, `cauchyPVAt` equals the
  ordinary integral, without needing integrability.
* `HasCauchyPVAt.translate`, `CauchyPVExistsAt.translate`, `cauchyPVAt_translate` — simultaneous
  translation of the curve, point, and integrand preserves the principal value.
* `HasCauchyPVAt.const_mul_curve`, `CauchyPVExistsAt.const_mul_curve`,
  `cauchyPVAt_const_mul_curve` — simultaneous nonzero scaling of the curve and point, with the
  integrand rescaled by `z ↦ c⁻¹ * f (c⁻¹ * z)`, preserves the principal value; the value form
  needs no existence hypothesis.
* `HasCauchyPVAt.symm`, `CauchyPVExistsAt.symm`, `cauchyPVAt_symm` — reversing the interval
  orientation negates the single-point principal value.
* `HasCauchyPVAt.concat`, `HasCauchyPVAt.concat_range` — principal values add over two adjacent
  intervals or a finite partition (`CauchyPVExistsAt.concat` and `CauchyPVExistsAt.concat_range`
  are the existence forms, and `cauchyPVAt_concat_range` computes the canonical finite value).

Migrated and adapted from the AINTLIB `LeanModularForms` project, file
`ForMathlib/ClassicalCPV.lean`, specialised to the raw-function (`γ : ℝ → ℂ` on `[a, b]`) design
used here, and strengthened with the truncated-integrability clause.
`intervalIntegrable_pow_inv_mul_deriv_truncated` comes instead from the same development's
`cpvIntegrand_higherOrder_intervalIntegrable`, in
`ForMathlib/HungerbuhlerWasem/MultiCrossingCPV.lean`, and its simple-pole case
`intervalIntegrable_inv_sub_truncated` from `cpvIntegrand_inv_intervalIntegrable` in that
development's `LocalCutoffs.lean`.

* N. Hungerbühler, M. Wasem, *Non-integer valued winding numbers and a generalized Residue
  Theorem*, arXiv:1808.00997.
-/

public section

noncomputable section

open Filter Topology

namespace TauCeti.Contour

/-- The **Cauchy principal value at `z₀`** of the contour integral `∮_γ f` exists with value `L`:
the truncated integrand along `γ` over `[a, b]`, excluding the symmetric `ε`-ball about `z₀`, is
eventually `IntervalIntegrable`, and its integral tends to `L` as `ε → 0⁺`. The integrability clause
prevents the `Tendsto` clause from being met vacuously through the convention that a Bochner
integral of a non-integrable function is `0`. Primary API predicate (raw `γ : ℝ → ℂ`, `[a, b]`). -/
def HasCauchyPVAt (γ : ℝ → ℂ) (a b : ℝ) (f : ℂ → ℂ) (z₀ : ℂ) (L : ℂ) : Prop :=
  (∀ᶠ ε in 𝓝[>] (0 : ℝ), IntervalIntegrable
      (fun t => if ‖γ t - z₀‖ > ε then f (γ t) * deriv γ t else 0) MeasureTheory.volume a b) ∧
    Tendsto (fun ε ↦ ∫ t in a..b, if ‖γ t - z₀‖ > ε then f (γ t) * deriv γ t else 0)
      (𝓝[>] 0) (𝓝 L)

/-- The **Cauchy principal value at `z₀`** of `∮_γ f`, excluding the symmetric `ε`-ball about `z₀`.
`limUnder`-based; returns junk when the limit does not exist, so use `HasCauchyPVAt` for the
predicate and `HasCauchyPVAt.cauchyPVAt_eq` to read the value off it. -/
def cauchyPVAt (γ : ℝ → ℂ) (a b : ℝ) (f : ℂ → ℂ) (z₀ : ℂ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) fun ε ↦
    ∫ t in a..b, if ‖γ t - z₀‖ > ε then f (γ t) * deriv γ t else 0

/-- The Cauchy principal value at `z₀` exists: shorthand for `∃ L, HasCauchyPVAt γ a b f z₀ L`. -/
def CauchyPVExistsAt (γ : ℝ → ℂ) (a b : ℝ) (f : ℂ → ℂ) (z₀ : ℂ) : Prop :=
  ∃ L : ℂ, HasCauchyPVAt γ a b f z₀ L

/-- Constructor for `HasCauchyPVAt` from its two clauses — eventual integrability of the excised
integrand and convergence of the excised integrals — without unfolding the definition. -/
theorem HasCauchyPVAt.intro {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ} {z₀ : ℂ} {L : ℂ}
    (hint : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IntervalIntegrable
      (fun t => if ‖γ t - z₀‖ > ε then f (γ t) * deriv γ t else 0) MeasureTheory.volume a b)
    (htendsto : Tendsto
      (fun ε ↦ ∫ t in a..b, if ‖γ t - z₀‖ > ε then f (γ t) * deriv γ t else 0) (𝓝[>] 0) (𝓝 L)) :
    HasCauchyPVAt γ a b f z₀ L :=
  ⟨hint, htendsto⟩

/-- Where the curve keeps distance `≥ m > 0` from `z₀`, every small enough truncation leaves the
integrand untouched, so the excised integrals are eventually the plain integral. -/
private theorem integral_excise_eventuallyEq {γ : ℝ → ℂ} {z₀ : ℂ} {f : ℂ → ℂ} {a b m : ℝ}
    (hm_pos : 0 < m) (h_far : ∀ t ∈ Set.uIcc a b, m ≤ ‖γ t - z₀‖) :
    (fun ε : ℝ => ∫ t in a..b, if ‖γ t - z₀‖ > ε then f (γ t) * deriv γ t else 0)
      =ᶠ[𝓝[>] (0 : ℝ)] fun _ => ∫ t in a..b, f (γ t) * deriv γ t := by
  filter_upwards [Ioo_mem_nhdsGT hm_pos] with ε hε
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [ite_eq_left (lt_of_lt_of_le hε.2 (h_far t ht))]

/-- **Away from the pole the principal value is the ordinary integral.** On an interval where the
curve keeps distance `≥ m > 0` from `z₀`, every small enough truncation leaves the integrand
untouched, so the principal value at `z₀` is the plain integral. Continuity of the curve is not
needed — the distance bound and the eventual integrability carry both clauses. The endpoints
are not assumed ordered; the bound is stated on `uIcc a b`. -/
theorem HasCauchyPVAt.of_dist_lower_bound {γ : ℝ → ℂ} {z₀ : ℂ} {f : ℂ → ℂ}
    {a b m : ℝ} (hm_pos : 0 < m) (h_far : ∀ t ∈ Set.uIcc a b, m ≤ ‖γ t - z₀‖)
    (h_int_tr : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IntervalIntegrable
      (fun t => if ‖γ t - z₀‖ > ε then f (γ t) * deriv γ t else 0) MeasureTheory.volume a b) :
    HasCauchyPVAt γ a b f z₀ (∫ t in a..b, f (γ t) * deriv γ t) :=
  HasCauchyPVAt.intro h_int_tr
    (Tendsto.congr' (integral_excise_eventuallyEq hm_pos h_far).symm tendsto_const_nhds)

/-- The convergence clause of `HasCauchyPVAt`: the excised integrals tend to the value. -/
theorem HasCauchyPVAt.tendsto {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ} {z₀ : ℂ} {L : ℂ}
    (h : HasCauchyPVAt γ a b f z₀ L) :
    Tendsto (fun ε ↦ ∫ t in a..b, if ‖γ t - z₀‖ > ε then f (γ t) * deriv γ t else 0)
      (𝓝[>] 0) (𝓝 L) :=
  h.2

/-- The integrability clause of `HasCauchyPVAt`: the excised integrand is eventually integrable. -/
theorem HasCauchyPVAt.eventually_intervalIntegrable {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ} {z₀ : ℂ}
    {L : ℂ} (h : HasCauchyPVAt γ a b f z₀ L) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), IntervalIntegrable
      (fun t => if ‖γ t - z₀‖ > ε then f (γ t) * deriv γ t else 0) MeasureTheory.volume a b :=
  h.1

/-- If `HasCauchyPVAt γ a b f z₀ L`, then `cauchyPVAt γ a b f z₀ = L`: the value function reads off
the limit whenever it exists. -/
theorem HasCauchyPVAt.cauchyPVAt_eq {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ} {z₀ : ℂ} {L : ℂ}
    (h : HasCauchyPVAt γ a b f z₀ L) : cauchyPVAt γ a b f z₀ = L :=
  h.2.limUnder_eq

/-- If the principal value exists, it holds at the canonical value `cauchyPVAt`. This recovers a
`HasCauchyPVAt` statement from mere existence, as the winding-number value definition needs. -/
theorem CauchyPVExistsAt.hasCauchyPVAt_cauchyPVAt {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ} {z₀ : ℂ}
    (h : CauchyPVExistsAt γ a b f z₀) :
    HasCauchyPVAt γ a b f z₀ (cauchyPVAt γ a b f z₀) := by
  obtain ⟨_, hL⟩ := h
  rwa [hL.cauchyPVAt_eq]

/-- **Avoidance.** If `γ` stays away from `z₀` throughout `[a, b]` and the ordinary contour
integrand is integrable there, the symmetric excision is eventually inert, so the principal value
exists and equals the ordinary contour integral. -/
theorem HasCauchyPVAt.of_avoidance {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ} {z₀ : ℂ}
    (h_cont : ContinuousOn γ (Set.uIcc a b)) (h_avoid : ∀ t ∈ Set.uIcc a b, γ t ≠ z₀)
    (hf_int : IntervalIntegrable (fun t => f (γ t) * deriv γ t) MeasureTheory.volume a b) :
    HasCauchyPVAt γ a b f z₀ (∫ t in a..b, f (γ t) * deriv γ t) := by
  obtain ⟨m, hm, hfar⟩ := exists_curve_dist_lower_bound h_cont h_avoid
  refine .of_dist_lower_bound hm hfar ?_
  filter_upwards [Ioo_mem_nhdsGT hm] with ε hε
  refine (intervalIntegrable_congr fun t ht => ?_).mpr hf_int
  exact ite_eq_left (hε.2.trans_le (hfar t (Set.uIoc_subset_uIcc ht)))

/-- Existence form of `HasCauchyPVAt.of_avoidance`. -/
theorem cauchyPVExistsAt_of_avoidance {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ} {z₀ : ℂ}
    (h_cont : ContinuousOn γ (Set.uIcc a b)) (h_avoid : ∀ t ∈ Set.uIcc a b, γ t ≠ z₀)
    (hf_int : IntervalIntegrable (fun t => f (γ t) * deriv γ t) MeasureTheory.volume a b) :
    CauchyPVExistsAt γ a b f z₀ :=
  ⟨_, HasCauchyPVAt.of_avoidance h_cont h_avoid hf_int⟩

/-- Reversing the interval orientation negates a single-point Cauchy principal value. -/
theorem HasCauchyPVAt.symm {γ : ℝ → ℂ} {a b : ℝ} {f : ℂ → ℂ} {z₀ L : ℂ}
    (h : HasCauchyPVAt γ a b f z₀ L) :
    HasCauchyPVAt γ b a f z₀ (-L) := by
  refine HasCauchyPVAt.intro ?_ ?_
  · filter_upwards [h.eventually_intervalIntegrable] with ε hε
    exact hε.symm
  · refine Filter.Tendsto.congr (fun ε => ?_) h.tendsto.neg
    exact (intervalIntegral.integral_symm (f :=
      fun t => if ‖γ t - z₀‖ > ε then f (γ t) * deriv γ t else 0) a b).symm

end TauCeti.Contour

end
