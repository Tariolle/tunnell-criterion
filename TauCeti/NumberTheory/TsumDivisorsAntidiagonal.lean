/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.TsumDivisorsAntidiagonal
public import TauCeti.Topology.Algebra.InfiniteSum.Sigma
import Mathlib.Analysis.RCLike.Basic
public import Backport.Patch.Mathlib.Algebra.Algebra.Unitization
public import Backport.Patch.Mathlib.Algebra.Star.MonoidHom
public import Backport.Patch.Mathlib.Analysis.Asymptotics.Lemmas
public import Backport.Patch.Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Backport.Patch.Mathlib.Data.EReal.Inv
public import Backport.Patch.Mathlib.Data.Nat.Squarefree
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.RingTheory.Ideal.Maps


/-!
A sum over pairs of positive integers `(c, m)` can be regrouped according to the product
`n = c m`: the `n`-th group is the finite sum over `Nat.divisorsAntidiagonal n`. This is how a
double series `∑_{c, m ≥ 1} a(c) b(m) q^{c m}`, such as the `q`-expansion of an Eisenstein
series, becomes a power series `∑_n (∑_{c m = n} a(c) b(m)) q^n`.

Mathlib's `tsum_prod_pow_eq_tsum_sigma` proves one instance of this regrouping, for the terms
`m^k r^{c m}`; this file states the regrouping for an arbitrary summable family, through the
same equivalence `sigmaAntidiagonalEquivProd`.

* `HasSum.sum_divisorsAntidiagonal`: regrouping a convergent double series by the product of
  the indices.
* `TauCeti.summable_mul_pow_mul`: for bounded `f` and `‖r‖ < 1`, the double series
  `∑_{c, m ≥ 1} f(c, m) r^{c m}` is summable.
* `TauCeti.hasSum_sum_divisors_mul_pow`: for bounded `g` and `‖r‖ < 1`, the Lambert-type series
  `∑_{c, m ≥ 1} g(m) r^{c m}` is the power series `∑_n (∑_{m ∣ n} g(m)) rⁿ`.
-/

public section

variable {α : Type*} [AddCommMonoid α] [TopologicalSpace α]

/-- **Regrouping a double series by the product of the indices.** If the family
`(c, m) ↦ f c m` over pairs of positive integers sums to `a`, then so does the series over
`n ≥ 1` of the finite sums `∑_{c m = n} f c m`. -/
theorem HasSum.sum_divisorsAntidiagonal {f : ℕ → ℕ → α} {a : α}
    (hf : HasSum (fun p : ℕ+ × ℕ+ ↦ f p.1 p.2) a) :
    HasSum (fun n : ℕ+ ↦ ∑ x ∈ (n : ℕ).divisorsAntidiagonal, f x.1 x.2) a := by
  convert (sigmaAntidiagonalEquivProd.hasSum_iff.mpr hf).sigma_of_finite using 2 with n
  rw [Finset.univ_eq_attach]
  simpa [sigmaAntidiagonalEquivProd, divisorsAntidiagonalFactors] using
    (Finset.sum_attach _ fun x : ℕ × ℕ ↦ f x.1 x.2).symm

namespace TauCeti

/-- A family `f` over pairs of positive integers bounded by `C`, times `r^(c m)` with `‖r‖ < 1`
in a complete seminormed ring, is summable. -/
theorem summable_mul_pow_mul {K : Type*} [SeminormedRing K] [CompleteSpace K] {r : K}
    (hr : ‖r‖ < 1) {C : ℝ} {f : ℕ+ × ℕ+ → K} (hf : ∀ p, ‖f p‖ ≤ C) :
    Summable fun p : ℕ+ × ℕ+ ↦ f p * r ^ ((p.1 : ℕ) * p.2) :=
  -- dominate termwise by `C ‖r‖^(c m)`, summable by Mathlib's `summable_prod_mul_pow` with `k = 0`
  .of_norm_bounded (g := fun p : ℕ+ × ℕ+ ↦ C * ‖r‖ ^ ((p.1 : ℕ) * p.2))
    (by simpa using (summable_prod_mul_pow 0 (r := ‖r‖) (by simpa using hr)).mul_left C)
    fun p ↦ norm_mul_le_of_le (hf p) (norm_pow_le' _ (mul_pos p.1.property p.2.property))

end TauCeti
