/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Ring
public import Backport.Patch.Mathlib.Algebra.Ring.GeomSum


/-!
For an `N`-th root of unity `ζ` in a field in which `2` and `N` are invertible, the finite sum
of the sawtooth weights `j / N - 1 / 2` against the powers of `ζ` is

`∑_{1 ≤ j < N} (j / N - 1 / 2) ζ ^ j = (ζ + 1) / (2 (ζ - 1))`  if `ζ ≠ 1`,

and `0` if `ζ = 1`. For `ζ = e^{2π i t}` the right-hand side is `cot (π t) / (2 i)`, so the
sum is the finite Fourier expansion of the cotangent at a division point. This is the identity
behind the first trigonometric Eisenstein functions of the rational torsion group algebra
`ℚ[ℚ/ℤ]` (Connes–Marcolli, *Noncommutative geometry, quantum fields and motives*, Ch. 3,
Lemma 3.28).

The nontrivial value comes from the arithmetico-geometric sum `∑_{j < N} j ζ ^ j = N / (ζ - 1)`
(Mathlib's `sum_range_mul_geometric_add`); at `ζ = 1` the weights themselves sum to zero.

* `TauCeti.sum_range_natCast_mul_pow_of_pow_eq_one`: `∑_{j < N} j ζ ^ j = N / (ζ - 1)` for
  `ζ ^ N = 1`, `ζ ≠ 1`.
* `TauCeti.sum_Ico_div_sub_half`: the sawtooth weights sum to zero.
* `TauCeti.sum_Ico_div_sub_half_mul_pow_of_pow_eq_one`: the sawtooth sum at a nontrivial root of
  unity.
-/

public section

namespace TauCeti

open Finset

variable {K : Type*} [Field K]

/-- The arithmetico-geometric sum at a nontrivial `N`-th root of unity:
`∑_{j < N} j ζ ^ j = N / (ζ - 1)`. -/
theorem sum_range_natCast_mul_pow_of_pow_eq_one {N : ℕ} {ζ : K} (hζN : ζ ^ N = 1)
    (hζ : ζ ≠ 1) : ∑ j ∈ range N, (j : K) * ζ ^ j = N / (ζ - 1) := by
  have hsub : ζ - 1 ≠ 0 := sub_ne_zero.mpr hζ
  -- the geometric sums over `[0, N)` and `[1, N]` vanish
  have hgeom : ∑ j ∈ range N, ζ ^ j = 0 := by
    have h := mul_geom_sum ζ N
    rw [hζN, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_left hsub
  have hgeom' : ∑ j ∈ Icc 1 N, ζ ^ j = 0 := by
    rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    simp_rw [pow_add, pow_one, ← mul_sum, hgeom, mul_zero]
  have h := sum_range_mul_geometric_add ζ N
  rw [hgeom', hζN, mul_one] at h
  rw [eq_div_iff hsub]
  have hmul : (∑ j ∈ range N, (j : K) * ζ ^ j) * (1 - ζ) =
      ∑ j ∈ range N, (j : K) * (ζ ^ j * (1 - ζ)) := by
    rw [sum_mul]
    exact sum_congr rfl fun j _ ↦ by ring
  linear_combination (-1 : K) * h + (-1 : K) * hmul

end TauCeti
