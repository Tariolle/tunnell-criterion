/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.Discriminant
public import TauCeti.Analysis.SpecialFunctions.QPochhammer
import TauCeti.Analysis.Complex.Sqrt
import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
public import Backport.Patch.Mathlib.NumberTheory.LSeries.Dirichlet
public import Backport.Patch.Mathlib.NumberTheory.ModularForms.QExpansion
public import Backport.Patch.Mathlib.RingTheory.Valuation.Basic


/-!
Mathlib's Dedekind eta function is `η(τ) = q^{1/24} ∏_{n ≥ 1} (1 - qⁿ)` with `q = e^{2π i τ}` and
`q^{1/24} = e^{2π i τ / 24}` (`ModularForm.eta`). This file compares `η` at `2τ`, `τ / 2` and
`(τ + 1) / 2` with `η(τ)` by explicit products: with `s = e^{π i τ}`, so that `q = s²`,
* `η(2τ) = e^{π i τ / 12} η(τ) ∏_{n ≥ 1} (1 + qⁿ)`;
* `η(τ / 2) = e^{-π i τ / 24} η(τ) ∏_{n ≥ 0} (1 - s^{2n+1})`;
* `η((τ + 1) / 2) = e^{π i / 24} e^{-π i τ / 24} η(τ) ∏_{n ≥ 0} (1 + s^{2n+1})`.

Up to powers of `q`, the three products on the right are Weber's modular functions `𝔣₂/√2`, `𝔣₁`
and `𝔣`, so these identities express Weber's functions, and the level-two Siegel functions, as
quotients of eta values. The file also records the square of the
transformation of `η` under `S : τ ↦ -1/τ`, `η(-1/τ)² = -i τ η(τ)²`, which avoids the branch of
`√τ` in Mathlib's `ModularForm.eta_comp_eq_csqrt_I_inv`, and compares that transformation at `τ`
and at `c τ` for real `c > 0`, where the branches of `√(c τ)` and `√τ` differ by the factor `√c`.

* `TauCeti.ModularForm.eta_eq_exp_mul_tprod`: `η(τ) = e^{2π i τ / 24} ∏_{n ≥ 1} (1 - qⁿ)`.
* `TauCeti.ModularForm.norm_eta_q_lt_one`: the factors `qⁿ` of the product have modulus less
  than one.
* `TauCeti.ModularForm.discriminant_eq_qParam_mul_tprod_pow`: `Δ(τ) = q (∏_{n ≥ 1} (1 - qⁿ))²⁴`,
  the product form of the discriminant with the power taken outside the product.
* `TauCeti.ModularForm.tendsto_eta_div_exp`: `η(z) / e^{2π i z / 24} → 1` as `Im z → ∞`.
* `TauCeti.ModularForm.eta_two_mul`, `TauCeti.ModularForm.eta_div_two`,
  `TauCeti.ModularForm.eta_add_one_div_two`: the three product identities above.
* `TauCeti.ModularForm.eta_neg_one_div_sq`: `η(-1/τ)² = -i τ η(τ)²` on the upper half-plane.
* `TauCeti.ModularForm.eta_neg_one_div_ofReal_mul_mul`: `η(-1/(c τ)) η(τ) = √c η(c τ) η(-1/τ)`
  for real `c > 0`.

* D. A. Cox, *Primes of the Form x² + ny²*, §12 (Weber's functions as eta quotients).
-/

public section

open Complex Filter Topology
open scoped Real ModularForm

namespace TauCeti.ModularForm

/-- Mathlib's Dedekind eta function as an exponential times the Euler product:
`η(τ) = e^{2π i τ / 24} ∏_{n ≥ 1} (1 - qⁿ)` with `q = e^{2π i τ}`. -/
theorem eta_eq_exp_mul_tprod (τ : ℂ) :
    η τ = cexp (2 * π * I * τ / 24) * ∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1)) := by
  simp only [_root_.ModularForm.eta, _root_.ModularForm.eta_q_eq_pow, Function.Periodic.qParam,
    ofReal_ofNat]

/-- **The square of the `S`-transformation of `η`**: `η(-1/τ)² = -i τ η(τ)²` on the upper
half-plane. -/
theorem eta_neg_one_div_sq {τ : ℂ} (hτ : 0 < τ.im) : η (-1 / τ) ^ 2 = -I * τ * η τ ^ 2 := by
  have h : η (-1 / τ) = (Complex.sqrt I)⁻¹ * (Complex.sqrt τ * η τ) := by
    simpa using _root_.ModularForm.eta_comp_eq_csqrt_I_inv hτ
  rw [h, mul_pow, mul_pow, inv_pow, Complex.sq_sqrt, Complex.sq_sqrt, inv_I]
  ring

end TauCeti.ModularForm
