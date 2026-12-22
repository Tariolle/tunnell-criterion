/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.Periodic
public import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
public import TauCeti.Algebra.Ring.Parity
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import TauCeti.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Module.Completion
import TauCeti.Topology.Algebra.InfiniteSum.NatInt
public import Backport.Patch.Mathlib.Analysis.Complex.Periodic
public import Backport.Patch.Mathlib.FieldTheory.IntermediateField.Basic
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic


/-!
For `‖q‖ < 1` in a complete normed field, the product `∏_{n ≥ 1} (1 - qⁿ w)` (the q-Pochhammer
symbol `(q w; q)_∞`) converges absolutely. This file records its convergence, the shift identity
obtained by splitting off the first factor, and its nonvanishing. It also introduces the theta
product `θ_q(w) = (w; q)_∞ (q w⁻¹; q)_∞ = (1 - w) ∏_{n ≥ 1} (1 - qⁿ w) (1 - qⁿ w⁻¹)` and proves its
convergence, its nonvanishing and its quasi-periodicity `θ_q(q w) = -w⁻¹ θ_q(w)`, and evaluates it
at `w = -1` and at `q = w²`. These evaluations, together with Euler's identity
`∏_{n ≥ 1} (1 + qⁿ) ∏_{n ≥ 0} (1 - q^{2n+1}) = 1`, compute the Siegel functions of level two. Its
evaluations at `q = w³` and at a primitive cube root of unity `w`, multiplied by an Euler function,
compute those of level three. Euler's two series expansions of `(z; q)_∞ = ∏_{n ≥ 0} (1 - z qⁿ)`
and of its reciprocal are the input to Jacobi's triple product identity. When
`q` and
`w` depend continuously on `τ` in an open set `U ⊆ ℂ` with `‖q‖ < 1` on `U`, the product converges
locally uniformly on `U`, and is holomorphic there when `q` and `w` are; for example
`q = e^{2π i τ}` on the upper half-plane. The locally uniform convergence and
holomorphy argument is adapted from `Mathlib.NumberTheory.ModularForms.DedekindEta`
(C. Birkbeck, D. Loeffler).

* `TauCeti.multipliable_one_sub_pow_mul`: for `‖q‖ < 1` the product `∏_{n ≥ 1} (1 - qⁿ w)`
  converges.
* `TauCeti.tprod_one_sub_pow_mul_eq`: `∏_{n ≥ 1} (1 - qⁿ w) = (1 - q w) ∏_{n ≥ 1} (1 - qⁿ (q w))`.
* `TauCeti.tprod_one_sub_pow_mul_ne_zero`: the product is nonzero when all of its factors are.
* `TauCeti.tendsto_tprod_one_sub_pow_mul`: `∏_{n ≥ 1} (1 - qⁿ w) → 1` when `q → 0` and
  `q w → 0`; `w` may be unbounded, and no completeness assumption is needed.
* `TauCeti.tprod_one_sub_pow_ne_zero`: the Euler function `∏_{n ≥ 1} (1 - qⁿ)` is nonzero.
* `TauCeti.norm_tprod_one_sub_pow_mul_le`, `TauCeti.norm_qTheta_le`: the bounds
  `‖∏_{n ≥ 1} (1 - qⁿ w)‖ ≤ exp (‖q‖ ‖w‖ / (1 - ‖q‖))` and
  `‖θ_q(w)‖ ≤ ‖1 - w‖ exp (‖q‖ (‖w‖ + ‖w‖⁻¹) / (1 - ‖q‖))` for `‖q‖ < 1`.
* `TauCeti.norm_tprod_one_sub_pow_mul_sub_one_le`,
  `TauCeti.norm_tprod_one_sub_pow_mul_sub_one_le_div`, `TauCeti.norm_tprod_one_add_pow_sub_one_le`:
  the product is close to `1` for small `q`,
  `‖∏_{n ≥ 1} (1 - qⁿ w) - 1‖ ≤ exp (‖q‖ ‖w‖ / (1 - ‖q‖)) - 1`, and
  `‖∏_{n ≥ 1} (1 - qⁿ w) - 1‖ ≤ ‖q‖ / (1 - 2‖q‖)` for `‖q‖ < 1/2` and `‖w‖ ≤ 1`, in particular
  `‖∏_{n ≥ 1} (1 + qⁿ) - 1‖ ≤ ‖q‖ / (1 - 2‖q‖)`.
* `TauCeti.multipliable_one_add_pow`, `TauCeti.multipliable_one_sub_pow_odd`,
  `TauCeti.multipliable_one_add_pow_odd`: for `‖q‖ < 1` the products `∏_{n ≥ 1} (1 + qⁿ)` and
  `∏_{n ≥ 0} (1 ∓ q^{2n+1})` converge.
* `TauCeti.qTheta`: the theta product `θ_q(w) = (1 - w) ∏_{n ≥ 1} (1 - qⁿ w) (1 - qⁿ w⁻¹)`.
* `TauCeti.multipliable_qTheta`, `TauCeti.qTheta_ne_zero`: for `‖q‖ < 1` the product in
  `θ_q(w)` converges, and `θ_q(w) ≠ 0` when `w` is not an integral power of `q`.
* `TauCeti.qTheta_mul_left`: its quasi-periodicity `θ_q(q w) = -w⁻¹ θ_q(w)` for
  `0 < ‖q‖ < 1` and `w ≠ 0`.
* `TauCeti.qTheta_one`, `TauCeti.differentiableOn_qTheta`, `TauCeti.hasDerivAt_qTheta_one`:
  `θ_q(1) = 0`, and for `‖q‖ < 1` the theta product is holomorphic on `ℂ \ {0}` with derivative
  `-(∏_{n ≥ 1} (1 - qⁿ))²` at `w = 1`.
* `TauCeti.qTheta_eq_mul_tprod_mul_tprod`: `θ_q(w)` is `1 - w` times its two half products.
* `TauCeti.differentiable_qTheta_exp`, `TauCeti.hasDerivAt_qTheta_exp_zero`: for `‖q‖ < 1`,
  `z ↦ θ_q(e^{2π i z})` is entire, with derivative `-2π i (∏_{n ≥ 1} (1 - qⁿ))²` at `z = 0`.
* `TauCeti.qTheta_neg_one`, `TauCeti.qTheta_sq_self`: `θ_q(-1) = 2 (∏_{n ≥ 1} (1 + qⁿ))²` and
  `θ_{s²}(s) = (∏_{n ≥ 0} (1 - s^{2n+1}))²`.
* `TauCeti.qTheta_pow_three_self_mul`, `TauCeti.qTheta_mul_tprod_of_sq_add_add_one_eq_zero`:
  `θ_{s³}(s) ∏_{n ≥ 1} (1 - s^{3n}) = ∏_{n ≥ 1} (1 - sⁿ)`, and
  `θ_q(ω) ∏_{n ≥ 1} (1 - qⁿ) = (1 - ω) ∏_{n ≥ 1} (1 - q^{3n})` for a primitive cube root of
  unity `ω`.
* `TauCeti.tprod_one_sub_pow_eq_tprod_one_sub_pow_odd_mul`,
  `TauCeti.tprod_one_add_pow_mul_tprod_one_sub_pow`: the Euler function `∏_{n ≥ 1} (1 - qⁿ)` is
  `∏_{n ≥ 0} (1 - q^{2n+1}) ∏_{n ≥ 1} (1 - q^{2n})`, and multiplying it by `∏_{n ≥ 1} (1 + qⁿ)`
  gives `∏_{n ≥ 1} (1 - q^{2n})`.
* `TauCeti.tprod_one_add_pow_mul_tprod_one_sub_pow_odd`: **Euler's identity**
  `∏_{n ≥ 1} (1 + qⁿ) ∏_{n ≥ 0} (1 - q^{2n+1}) = 1` for `‖q‖ < 1`, the analytic form of the
  equinumerosity of partitions into distinct parts and into odd parts.
* `TauCeti.tprod_one_sub_pow_odd_ne_zero`, `TauCeti.tprod_one_add_pow_ne_zero`,
  `TauCeti.tprod_one_add_pow_odd_ne_zero`: `∏_{n ≥ 0} (1 ∓ q^{2n+1}) ≠ 0` and
  `∏_{n ≥ 1} (1 + qⁿ) ≠ 0` for `‖q‖ < 1`.
* `TauCeti.tprod_one_sub_div_one_add_pow_eq_tprod_one_sub_pow_odd_sq_mul`,
  `TauCeti.tprod_one_sub_div_one_add_pow_eq_div`: the ratio product
  `∏_{n ≥ 1} ((1 - qⁿ) / (1 + qⁿ))` splits as `(∏_{n ≥ 1} (1 - qⁿ)) / (∏_{n ≥ 1} (1 + qⁿ))`
  and equals `(∏_{n ≥ 0} (1 - q^{2n+1}))² ∏_{n ≥ 1} (1 - q^{2n})`.
* `TauCeti.hasDerivAt_tprod_one_sub_pow_odd`: the odd product `∏_{n ≥ 0} (1 - s^{2n+1})` has
  derivative `-1` at `s = 0`.
* `TauCeti.tendsto_tprod_one_sub_pow_odd_pow_sub_neg_div`: for `P(s) = ∏_{n ≥ 0} (1 - s^{2n+1})`,
  `(P(s)ᵏ - P(-s)ᵏ) / s → -2k` as `s → 0`.
* `TauCeti.tendsto_tprod_one_sub_qParam_pow_odd_pow`: `P(q)ᵏ → 1` at `i∞`, for
  `q = e^{2π i τ}` on the upper half-plane.
* `TauCeti.multipliable_one_sub_mul_pow`, `TauCeti.tendsto_qPochhammer_atTop`: for `‖q‖ < 1` the
  infinite q-Pochhammer product `(z; q)_∞ = ∏_{n ≥ 0} (1 - z qⁿ)` converges, and is the limit of
  the finite products `(z; q)_N` (`TauCeti.qPochhammer`); these do not vanish when `‖z‖ < 1`
  (`TauCeti.qPochhammer_ne_zero_of_norm_lt_one`).
* `TauCeti.tprod_one_sub_mul_pow_eq_qPochhammer_mul`: for `‖q‖ < 1` the infinite product splits
  as `(z; q)_∞ = (z; q)_N (z q^N; q)_∞`.
* `TauCeti.hasSum_tprod_one_sub_mul_pow`, `TauCeti.hasSum_inv_tprod_one_sub_mul_pow`: **Euler's
  expansions** `(z; q)_∞ = ∑_{k ≥ 0} (-1)ᵏ q^{k(k-1)/2} zᵏ / (q; q)_k` for every `z`, and
  `1 / (z; q)_∞ = ∑_{k ≥ 0} zᵏ / (q; q)_k` for `‖z‖ < 1`, the latter absolutely convergent
  (`TauCeti.summable_norm_pow_div_qPochhammer`). Both follow from the q-difference equation
  `F(z) = (1 - z) F(z q)` of `F = (z; q)_∞`, iterated towards `z = 0`.
* `TauCeti.hasProdLocallyUniformlyOn_one_sub_pow_mul`: for `q` and `w` continuous on an open set
  `U` with `‖q‖ < 1` there, `∏_{n ≥ 1} (1 - q(τ)ⁿ w(τ))` converges locally uniformly on `U`.
* `TauCeti.differentiableOn_tprod_one_sub_pow_mul`: for `q` and `w` holomorphic on such a `U`,
  so is this product.
-/

public section

namespace TauCeti

section NormedField

variable {𝕜 : Type*} [NormedField 𝕜]

/-- For `‖q‖ < 1` the norms `‖qⁿ⁺¹ w‖` are summable. -/
theorem summable_norm_pow_succ_mul {q : 𝕜} (hq : ‖q‖ < 1) (w : 𝕜) :
    Summable fun n : ℕ ↦ ‖q ^ (n + 1) * w‖ := by
  simpa [norm_pow, pow_succ, mul_assoc] using
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_right (‖q‖ * ‖w‖)

variable [CompleteSpace 𝕜]

omit [CompleteSpace 𝕜] in
/-- If the factors `1 - qⁿ⁺¹ w` are nonzero, so is `∏_{n ≥ 1} (1 - qⁿ w)`. If the product is not
multipliable, it is `1` by convention. -/
theorem tprod_one_sub_pow_mul_ne_zero {q : 𝕜} (hq : ‖q‖ < 1) {w : 𝕜}
    (h : ∀ n : ℕ, 1 - q ^ (n + 1) * w ≠ 0) : ∏' n : ℕ, (1 - q ^ (n + 1) * w) ≠ 0 := by
  by_cases hm : Multipliable fun n : ℕ ↦ 1 - q ^ (n + 1) * w
  swap
  · rw [tprod_eq_one_of_not_multipliable hm]
    exact one_ne_zero
  intro h0
  -- transport the product along the isometric embedding of `𝕜` into its completion
  let ι : 𝕜 →+* UniformSpace.Completion 𝕜 := UniformSpace.Completion.coeRingHom
  have hι : Continuous ι := UniformSpace.Completion.continuous_coe 𝕜
  have hmap := (hm.hasProd.map ι hι).tprod_eq
  rw [Function.comp_def, h0, map_zero] at hmap
  refine tprod_one_add_ne_zero_of_summable
    (f := fun n : ℕ ↦ -(ι q ^ (n + 1) * ι w)) (fun n ↦ ?_) ?_ ?_
  · rw [← sub_eq_add_neg, ← map_pow, ← map_mul, ← map_one ι, ← map_sub]
    exact (map_ne_zero ι).2 (h n)
  · have hnorm : ∀ x : 𝕜, ‖ι x‖ = ‖x‖ := UniformSpace.Completion.norm_coe
    simpa only [norm_neg, ← map_pow, ← map_mul, hnorm] using summable_norm_pow_succ_mul hq w
  · convert hmap using 3 with n
    simp [ι, sub_eq_add_neg]

omit [CompleteSpace 𝕜] in
/-- For `‖q‖ < 1` the Euler function `∏_{n ≥ 1} (1 - qⁿ)` is nonzero. -/
theorem tprod_one_sub_pow_ne_zero {q : 𝕜} (hq : ‖q‖ < 1) : ∏' n : ℕ, (1 - q ^ (n + 1)) ≠ 0 := by
  refine (tprod_congr fun n ↦ by rw [mul_one]).symm.trans_ne
    (tprod_one_sub_pow_mul_ne_zero hq (w := 1) fun n h ↦ ?_)
  have h1 := norm_pow_lt_one hq n.succ_ne_zero
  rw [mul_one, sub_eq_zero] at h
  simp [← h] at h1

section EulerExpansions

/-! ### Euler's expansions of `(z; q)_∞` and `1 / (z; q)_∞` -/

open Filter Topology

end EulerExpansions

end NormedField

section NontriviallyNormedField

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]

end NontriviallyNormedField

section LocallyUniform

variable {q w : ℂ → ℂ} {U : Set ℂ}

end LocallyUniform

section Holomorphic

variable {q : ℂ}

end Holomorphic

end TauCeti
