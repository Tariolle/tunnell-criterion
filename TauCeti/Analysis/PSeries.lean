/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues
public import Backport.Patch.Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Backport.Patch.Mathlib.Analysis.Normed.Lp.LpEquiv
public import Backport.Patch.Mathlib.Data.Fin.Tuple.Sort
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
`∑' m : ℕ, m ^ (-t) ≤ 2` for every real `t ≥ 2`. Mathlib supplies the exact value at the endpoint,
`ζ (2) = π ^ 2 / 6`, and summability throughout `t > 1`, but no inequality valid across a range of
exponents; that is what this file adds.

The bound is deliberately lossy. The supremum over `t ≥ 2` is `ζ (2) = 1.6449…`, so `2` gives away
about 18%. A round constant is the useful thing to expose: consumers carry it through chains of
inequalities and none of them wants `π` in the goal.

Nothing here is specific to any application, and the file contains no number theory. The `m = 0`
term is `0`, by the junk value of `0 ^ (-t)`.

The file also records the value `π ^ 2 / 3` of `∑_{n ∈ ℤ} n⁻²`, and the tail bound
`∑_{k ∈ s} k⁻² ≤ 2 / (m + 1)` for a finite set `s` of natural numbers above `m`. The summability
over `ℤ` of the shifted weights `(1 + |n|) ^ r` for `r < -1` is in
`TauCeti.Analysis.PSeries.Shifted`, which needs none of the zeta values used here.

A weighted family of radii with finite sublevel sets also has summable reciprocal powers
when its weighted counts grow at a smaller exponent. The proof partitions the radii into
dyadic annuli and compares their contributions with a geometric series.

* `TauCeti.tsum_nat_rpow_neg_le_two` — `∑' m : ℕ, m ^ (-t) ≤ 2` for `2 ≤ t`.
* `TauCeti.hasSum_int_inv_sq` — `∑_{n ∈ ℤ} n⁻² = π ^ 2 / 3`.
* `TauCeti.sum_inv_sq_le_two_div_of_forall_lt` — `∑_{k ∈ s} k⁻² ≤ 2 / (m + 1)` for a finite set
  `s` of natural numbers `k > m`.
* `TauCeti.summable_mul_rpow_of_count_growth` — weighted reciprocal powers are summable
  when sublevel counts grow at a smaller exponent.
* `TauCeti.summable_norm_inv_natCast_add_one_zpow` — `∑ k : ℕ, ‖((k + 1) ^ n)⁻¹‖` converges in
  an `RCLike` field for an integer exponent `n > 1`.
* `TauCeti.not_summable_norm_zpow_neg_add_mul` — along a nonvanishing arithmetic progression
  `w + v n` in `ℂ`, the norms of the inverse `k`-th powers are not summable for `k < 2`.
* `TauCeti.tsum_Ioi_le_of_le_rpow` — a nonnegative sequence bounded by `E (m + n₀) ^ (e - s)`
  with `e ≤ 0` and `1 < s` has tails `∑_{m > n}` bounded by a multiple of `(n + 1 + n₀) ^ e`.
-/

public section

namespace TauCeti

open Filter Topology

/-- Along a nonvanishing arithmetic progression `w + v n`, the norms of the inverse `k`-th powers
are not summable for `k < 2`: they are bounded below by a multiple of the harmonic series. -/
theorem not_summable_norm_zpow_neg_add_mul {k : ℕ} {v : ℂ} (hk : k < 2) {w : ℂ}
    (hne : ∀ n : ℕ, w + v * n ≠ 0) :
    ¬ Summable fun n : ℕ ↦ ‖(w + v * n) ^ (-(k : ℤ))‖ := by
  intro h1
  set C : ℝ := ‖w‖ + ‖v‖ + 1 with hC
  have hC1 : 1 ≤ C := by linarith [norm_nonneg w, norm_nonneg v]
  -- the harmonic lower bound `‖w + v n‖ ≤ C (n + 1)`, hence `1 / (C (n + 1)) ≤ ‖(w + v n)⁻ᵏ‖`
  have hbound (n : ℕ) : 1 / (C * (n + 1)) ≤ ‖(w + v * n) ^ (-(k : ℤ))‖ := by
    have hpos : 0 < ‖w + v * n‖ := norm_pos_iff.mpr (hne n)
    have hle : ‖w + v * n‖ ≤ C * (n + 1) := by
      calc ‖w + v * n‖ ≤ ‖w‖ + ‖v‖ * n := by
            refine (norm_add_le _ _).trans ?_
            simp
        _ ≤ C * (n + 1) := by
            rw [hC]
            have : (0 : ℝ) ≤ n := n.cast_nonneg
            nlinarith [norm_nonneg w, norm_nonneg v]
    interval_cases k
    · simp only [Nat.cast_zero, neg_zero, zpow_zero, norm_one]
      rw [div_le_one (by positivity)]
      nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    · simp only [Nat.cast_one, zpow_neg, zpow_one, norm_inv]
      rw [← one_div]
      exact one_div_le_one_div_of_le hpos hle
  have h2 : Summable fun n : ℕ ↦ 1 / (C * (n + 1)) :=
    h1.of_nonneg_of_le (fun n ↦ by positivity) hbound
  have h3 : Summable fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) := by
    refine (h2.mul_left C).congr fun n ↦ ?_
    push_cast
    field_simp
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp h3)

end TauCeti
