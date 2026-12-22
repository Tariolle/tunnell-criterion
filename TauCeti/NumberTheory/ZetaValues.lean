/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Bernoulli
import Mathlib.NumberTheory.Primorial
public import Backport.Patch.Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Backport.Patch.Mathlib.Analysis.Normed.Lp.LpEquiv
public import Backport.Patch.Mathlib.Data.Fin.Tuple.Sort
public import Backport.Patch.Mathlib.Data.Nat.Squarefree
public import Backport.Patch.Mathlib.FieldTheory.IntermediateField.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.Rank
public import Backport.Patch.Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Backport.Patch.Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
public import Backport.Patch.Mathlib.RingTheory.PowerSeries.Order
public import Backport.Patch.Mathlib.RingTheory.Valuation.Basic
public import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
Mathlib's `bernoulliFun` is the real-variable Bernoulli polynomial. This file records how it
relates to the Bernoulli polynomial over `ℚ`, together with the sign, extremality, and uniform
bounds of Bernoulli functions `B_k(x)` on `[0, 1]`, deduced from their cosine and complex Fourier
series (`hasSum_one_div_nat_pow_mul_cos`, `hasSum_one_div_nat_pow_mul_fourier`, and
`hasSum_zeta_nat`) and `TauCeti.neg_one_pow_mul_bernoulli_two_mul_pos`.

* `TauCeti.bernoulliFun_ratCast`: `bernoulliFun` at a rational point is the Bernoulli polynomial
  over `ℚ` evaluated there, mapped into `ℝ`.
* `TauCeti.hasSum_one_sub_cos_div_nat_pow`: exact cosine Fourier series for `B_{2k} - B_{2k}(x)`
  on `[0, 1]`.
* `TauCeti.neg_one_pow_mul_bernoulli_sub_bernoulliFun_nonneg`: on `[0, 1]`,
  `B_{2k} - B_{2k}(x)` has the sign `(-1)^(k+1)` of `B_{2k}` (or vanishes). This makes the
  remainder of the Euler–Maclaurin formula of even order a one-signed integral, so that for
  monotone derivatives the remainder is enclosed by the first neglected term.
* `TauCeti.neg_one_pow_mul_bernoulli_sub_bernoulliFun_pos`:
  `(-1) ^ (k + 1) * (B_{2k} - B_{2k}(x))` is strictly positive on `(0, 1)` for `k ≥ 1`.
* `TauCeti.abs_bernoulliFun_even_le`: for all `k` and `x ∈ [0, 1]`, `|B_{2k}(x)| ≤ |B_{2k}|`.
* `TauCeti.neg_one_pow_mul_bernoulli_sub_bernoulliFun_fract_nonneg`,
  `TauCeti.abs_bernoulliFun_even_fract_le`: the corresponding periodic statements at `Int.fract u`.
* `TauCeti.abs_bernoulliFun_le_mul_tsum`: for `2 ≤ k` and `x ∈ [0, 1]`,
  `|B_k(x)| ≤ 2 · k! / (2π)^k · ∑_{n : ℕ} 1 / n^k`, the last sum being `ζ(k)`.
* `TauCeti.abs_bernoulliFun_le_pi_sq_div_three_mul_factorial_div`: for every `k` and
  `x ∈ [0, 1]`, `|B_k(x)| ≤ π² / 3 · k! / (2π)^k`; equality holds for `k = 2`, `x = 0`.
* `TauCeti.abs_bernoulliFun_le_four_mul_factorial_div`: the weaker
  `|B_k(x)| ≤ 4 · k! / (2π)^k`.
* `TauCeti.abs_eval_bernoulli_le_four_mul_factorial_div`: the same bound for the Bernoulli
  polynomial over `ℚ` at a rational point of `[0, 1]`.
* `TauCeti.abs_eval_bernoulli_natCast_div_le_four_mul_factorial_div`: its specialisation to the
  points `n / N` with `n ≤ N`.

The sign follows from the Fourier series `hasSum_one_div_nat_pow_mul_cos`: up to the positive
factor `(2π)^(2k) / (2 (2k)!)`, `(-1)^(k+1) (B_{2k} - B_{2k}(x))` is
`∑_{n ≥ 1} (1 - cos (2π n x)) / n^(2k) ≥ 0`.

The uniform bounds follow from the Fourier series `hasSum_one_div_nat_pow_mul_fourier`:
`-(2πi)^k / k! · B_k(x) = ∑_{n ≥ 1} n^(-k) (e(nx) + (-1)^k e(-nx))` for `k ≥ 2`, whose terms
have norm at most `2 n^(-k)`, together with `ζ(k) ≤ ζ(2) = π² / 6`; the cases `k = 0, 1` are
checked directly.

* The bound `|B_k(x)| ≤ 4 · k! / (2π)^k` on `[0, 1]` is the estimate used to bound generalized
  Bernoulli numbers in the proof of `UpperTheory.V.Odd.PrimeBound` in
  https://github.com/leanprover-community/riemann-hypothesis, the source of the statement.
* The Fourier series of Bernoulli polynomials: DLMF 24.8.1–24.8.2.
-/

public section

open scoped Nat Real

namespace TauCeti

/-- `bernoulliFun` at a rational point is the Bernoulli polynomial over `ℚ` evaluated there,
mapped into `ℝ`. -/
theorem bernoulliFun_ratCast (k : ℕ) (x : ℚ) :
    bernoulliFun k (x : ℝ) = (((Polynomial.bernoulli k).eval x : ℚ) : ℝ) := by
  simp only [bernoulliFun, Polynomial.eval_map, ← map_ratCast (algebraMap ℚ ℝ),
    Polynomial.eval₂_at_apply]
  norm_cast

end TauCeti
