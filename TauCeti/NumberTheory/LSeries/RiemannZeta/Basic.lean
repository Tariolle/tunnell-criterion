/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Analysis.PSeriesComplex
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Int.Interval
import TauCeti.Analysis.PSeries
import Mathlib.NumberTheory.LSeries.Convergence
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.MellinTransform
public import Backport.Patch.Mathlib.Algebra.Order.Group.Cyclic
public import Backport.Patch.Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Endomorphism
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Backport.Patch.Mathlib.NumberTheory.LSeries.Dirichlet
public import Backport.Patch.Mathlib.RingTheory.FractionalIdeal.Basic
public import Backport.Patch.Mathlib.RingTheory.Int.Basic
public import Backport.Patch.Mathlib.RingTheory.Localization.NumDen
public import Backport.Patch.Mathlib.RingTheory.Trace.Basic
public import Backport.Patch.Mathlib.RingTheory.Valuation.ValuativeRel.Basic


/-!
For a real `s > 1`, Mathlib's `riemannZeta s` is the sum of the complex Dirichlet series
`∑ 1 / n ^ s`. This file records the corresponding statements for the real series: the real
`p`-series `∑ (n + 1) ^ (-s)` sums to the real part of `riemannZeta s`, giving
`‖ζ(s)‖ ≤ Re ζ(Re s)` on `Re s > 1` and (via `TauCeti.tsum_nat_rpow_neg_le_two`)
`‖ζ(s)‖ ≤ 2` and `Re ζ(s) ≤ 2` on `Re s ≥ 2`. By conjugation symmetry (`riemannZeta_conj`),
`riemannZeta` is real-valued along the entire real axis
(`((riemannZeta s).re : ℂ) = riemannZeta s`). Together with Mathlib's
`riemannZeta_re_pos_of_one_lt` and `riemannZeta_im_eq_zero_of_one_lt`, this identifies the real
normalizing constant of a `p`-series, as needed for the Zipf law on the positive integers.

The file also proves that `riemannZeta` is measurable, so that families of laws normalized by its
real values are measurable in their parameter.

On the critical strip the series diverges, and the sign of `ζ(σ)` for real `0 < σ < 1` comes from
the alternating series `η(s) = ∑ (-1) ^ (n + 1) n⁻ˢ = (1 - 2 ^ (1 - s)) ζ(s)`. Its partial sums
are `0` or `1`, so partial summation continues it to `Re s > 0` as
`s ∫_1^∞ A(t) t^(-s-1) dt` with `0 ≤ A(t) ≤ 1` and `A = 1` on `[1, 2)`. For real `0 < σ < 1`
this integral is positive while `1 - 2 ^ (1 - σ)` is negative, so `ζ(σ) < 0`. This is the sign
of the zeta factor in the products of L-functions with nonnegative coefficients used in
Siegel's theorem on real zeros.

* `TauCeti.ofReal_riemannZeta_re` and `TauCeti.ofReal_riemannZeta_ofReal_re`:
  `((riemannZeta s).re : ℂ) = riemannZeta s` whenever `s.im = 0` (in particular for real `s`);
* `TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re`: `∑ (n + 1) ^ (-s) = Re ζ(s)` for `s > 1`;
* `TauCeti.hasSum_nat_rpow_neg_riemannZeta_re`: the same series indexed from `n = 0` with the
  vanishing term `0 ^ (-s)`;
* `TauCeti.hasSum_pnat_rpow_neg_inv_sub_one_add_riemannZeta₀_re`: the same series over the
  positive integers, with the pole at `s = 1` split off as `(s - 1)⁻¹ + Re ζ₀(s)`;
* `TauCeti.norm_riemannZeta_le`, `TauCeti.norm_riemannZeta_le_two`, and
  `TauCeti.riemannZeta_re_le_two`: `‖ζ(s)‖ ≤ Re ζ(Re s)` for `Re s > 1`, and `‖ζ(s)‖ ≤ 2` and
  `Re ζ(s) ≤ 2` for `Re s ≥ 2`;
* `TauCeti.one_lt_riemannZeta_re` and `TauCeti.strictAntiOn_riemannZeta_re`: `1 < Re ζ(σ)` for
  real `σ > 1`, and `σ ↦ Re ζ(σ)` is strictly decreasing on `(1, ∞)`.
* `TauCeti.tendsto_sub_one_mul_riemannZeta_nhdsGT`: `(x - 1) ζ(x) → 1` as real `x → 1⁺`.
* `TauCeti.measurable_riemannZeta`: the Riemann zeta function is measurable.
* `TauCeti.LSeries_neg_one_pow_add_one_eq_mul_riemannZeta`: the alternating series
  `∑ (-1) ^ (n + 1) n⁻ˢ` is `(1 - 2 ^ (1 - s)) ζ(s)` for `Re s > 1`.
* `TauCeti.hasSum_two_mul_add_one_cpow_neg_riemannZeta`: the odd terms `∑ (2 k + 1) ^ (-s)` of the
  zeta series sum to `(1 - 2 ^ (-s)) ζ(s)` for `Re s > 1`.
* `TauCeti.one_sub_two_cpow_mul_riemannZeta_eq_mul_integral`: the partial-summation integral of
  the alternating series represents `(1 - 2 ^ (1 - s)) ζ(s)` on `Re s > 0`, `s ≠ 1`.
* `TauCeti.riemannZeta_lt_zero`: `ζ(σ)` is a negative real number for real `0 < σ < 1`.

* H. Davenport, *Multiplicative Number Theory*, the chapter on Siegel's theorem.
-/

public section

open Complex Filter Finset
open scoped Topology ComplexOrder

namespace TauCeti

/-- **The residue of `ζ` at `1` along the reals.** `(x - 1) ζ(x) → 1` as the real variable `x`
tends to `1` from the right. -/
theorem tendsto_sub_one_mul_riemannZeta_nhdsGT :
    Tendsto (fun x : ℝ ↦ ((x : ℂ) - 1) * riemannZeta x) (𝓝[>] 1) (𝓝 1) :=
  riemannZeta_residue_one.comp <| tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((continuous_ofReal.tendsto' 1 1 ofReal_one).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun x hx ↦ by simpa using (Set.mem_Ioi.mp hx).ne')

end TauCeti
