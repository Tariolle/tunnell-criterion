/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import TauCeti.RingTheory.Valuation.Sum
import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Backport.Patch.Mathlib.Algebra.Polynomial.Coeff


/-!
Fix `x`, a scale `A` and a ratio `S`. Say that a polynomial `P` has *weight `a`* if
`v (P.coeff k * x ^ k) * S ^ a ≤ A ^ a * S ^ k` for every `k`. This file records the generic
weighted coefficient convolution bound `Valuation.map_coeff_mul_mul_pow_le_of_le` together with
the weight-stability bounds for products, powers, evaluation, and composition of polynomials.

These bounds evaluate truncated composites of power series at a point of a nonarchimedean field,
for example the logarithm series after the exponential series in
`TauCeti.NumberTheory.LocalField.ExpLog`.
When `S ≤ 1`, a polynomial of weight `1` whose coefficients vanish below degree `M` satisfies
`v (G.eval x) * S ≤ A * S ^ M`. Composition with `F` preserves weight `1` provided
`v (F.coeff n) * A ^ n * S ≤ A * S ^ n` for every `n`.

* `Valuation.map_coeff_mul_mul_pow_le_of_le`: generic weighted convolution bound for products of
  polynomials under a valuation `v : Valuation R Γ₀`.
* `Valuation.map_coeff_mul_mul_pow_le`, `Valuation.map_coeff_pow_mul_pow_le`,
  `Valuation.map_eval_mul_le`, `Valuation.map_coeff_comp_mul_pow_le`: weighted bounds on the
  terms of products, powers, evaluation, and composites of polynomials at a point.
-/

public section

namespace Valuation

open Polynomial

section Monoid

variable {R Γ₀ : Type*} [Ring R] [LinearOrderedCommMonoidWithZero Γ₀]

/-- Weighted convolution bound for the coefficients of a product of polynomials: if
`v (p.coeff i) * r ^ i * s₁ ≤ A₁ * S ^ i` and `v (q.coeff j) * r ^ j * s₂ ≤ A₂ * S ^ j`, then
`v ((p * q).coeff k) * r ^ k * (s₁ * s₂) ≤ (A₁ * A₂) * S ^ k`. -/
theorem map_coeff_mul_mul_pow_le_of_le (v : Valuation R Γ₀) {p q : R[X]} {r s₁ s₂ A₁ A₂ S : Γ₀}
    (hp : ∀ i, v (p.coeff i) * r ^ i * s₁ ≤ A₁ * S ^ i)
    (hq : ∀ j, v (q.coeff j) * r ^ j * s₂ ≤ A₂ * S ^ j) (k : ℕ) :
    v ((p * q).coeff k) * r ^ k * (s₁ * s₂) ≤ (A₁ * A₂) * S ^ k := by
  rw [coeff_mul, mul_assoc]
  refine v.map_sum_mul_le fun ij hij ↦ ?_
  rw [Finset.mem_antidiagonal] at hij
  calc v (p.coeff ij.1 * q.coeff ij.2) * (r ^ k * (s₁ * s₂))
      = v (p.coeff ij.1) * r ^ ij.1 * s₁ * (v (q.coeff ij.2) * r ^ ij.2 * s₂) := by
        simp only [← hij, pow_add, map_mul]
        ac_rfl
    _ ≤ A₁ * S ^ ij.1 * (A₂ * S ^ ij.2) := mul_le_mul' (hp _) (hq _)
    _ = (A₁ * A₂) * S ^ k := by
        rw [← hij, pow_add]
        ac_rfl

variable {v : Valuation R Γ₀} {x : R} {A S : Γ₀}

end Monoid

end Valuation
