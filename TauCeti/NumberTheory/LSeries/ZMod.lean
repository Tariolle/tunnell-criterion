/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import TauCeti.Analysis.Fourier.ZMod
import TauCeti.NumberTheory.ZetaValues
public import Backport.Patch.Mathlib.Algebra.Order.Group.Cyclic
public import Backport.Patch.Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Backport.Patch.Mathlib.Analysis.Normed.Lp.LpEquiv
public import Backport.Patch.Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Endomorphism
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Backport.Patch.Mathlib.Data.Fin.Tuple.Sort
public import Backport.Patch.Mathlib.Data.Nat.Squarefree
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.Rank
public import Backport.Patch.Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Backport.Patch.Mathlib.NumberTheory.DirichletCharacter.Basic
public import Backport.Patch.Mathlib.RingTheory.FractionalIdeal.Basic
public import Backport.Patch.Mathlib.RingTheory.Int.Basic
public import Backport.Patch.Mathlib.RingTheory.Localization.NumDen
public import Backport.Patch.Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
public import Backport.Patch.Mathlib.RingTheory.PowerSeries.Order
public import Backport.Patch.Mathlib.RingTheory.Trace.Basic
public import Backport.Patch.Mathlib.RingTheory.Valuation.ValuativeRel.Basic
public import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
For a function `Φ` on `ZMod N` and a natural number `k ≥ 2`, the absolutely convergent series
`∑_{n ∈ ℤ} Φ(n) n⁻ᵏ` (whose term at `n = 0` is `0`) has the value
`-(2πi)ᵏ / (k! N) ∑_{j mod N} 𝓕Φ(j) Bₖ(j / N)`,
where `𝓕Φ` is the discrete Fourier transform of `Φ`, `Bₖ` is the `k`-th Bernoulli polynomial and
`j` is read as its representative in `[0, N)`. So up to the factor `(2πi)ᵏ` the value is a
combination of the values of `𝓕Φ` with rational coefficients depending only on `N` and `k`.

These sums are the constant terms of the Eisenstein series of level `N` at the cusps. The formula
shows that they have bounded denominators: if `Φ` takes values in a subring `R ⊆ ℂ` containing the
`N`-th roots of unity, then a positive integer `D` depending only on `N` and `k` makes
`D (2πi)⁻ᵏ ∑_{n ∈ ℤ} Φ(n) n⁻ᵏ` an element of `R`.

The proof expands `Φ` by Fourier inversion into the additive characters `n ↦ e^{2πi j n / N}`
and sums each against `n⁻ᵏ` by the Fourier series of the periodized Bernoulli polynomial,
Mathlib's `hasSum_one_div_pow_mul_fourier_mul_bernoulliFun`, as in the special case of Dirichlet
characters, `DirichletCharacter.gaussSum_mul_tsum_inv_pow_eq_generalizedBernoulli`.

* `ZMod.hasSum_mul_zpow_neg_bernoulli`: the value of `∑_{n ∈ ℤ} Φ(n) n⁻ᵏ`.
* `ZMod.exists_natCast_mul_tsum_div_mem`: the bounded denominators of these values.

* L. C. Washington, *Introduction to Cyclotomic Fields*, Chapter 4.
-/

public section

open Complex
open scoped Real

namespace ZMod

variable {N : ℕ} [NeZero N]

/-- **The series of a periodic function against `n⁻ᵏ`.** For `Φ : ZMod N → ℂ` and `k ≥ 2`,
`∑_{n ∈ ℤ} Φ(n) n⁻ᵏ = -(2πi)ᵏ / (k! N) ∑_{j mod N} 𝓕Φ(j) Bₖ(j / N)`, where `𝓕Φ` is the discrete
Fourier transform, `Bₖ` the `k`-th Bernoulli polynomial, and `j` runs over the representatives
`0 ≤ j < N`. -/
theorem hasSum_mul_zpow_neg_bernoulli (Φ : ZMod N → ℂ) {k : ℕ} (hk : 2 ≤ k) :
    HasSum (fun n : ℤ ↦ Φ n * (n : ℂ) ^ (-(k : ℤ)))
      (-(2 * π * I) ^ k / (k.factorial * N) *
        ∑ j : ZMod N, 𝓕 Φ j * (((Polynomial.bernoulli k).eval ((j.val : ℚ) / N) : ℚ) : ℂ)) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  -- Fourier inversion expands `Φ` into the additive characters
  have hinv (n : ℤ) : Φ n = (N : ℂ)⁻¹ * ∑ j : ZMod N, 𝓕 Φ j * stdAddChar (j * (n : ZMod N)) := by
    conv_lhs => rw [← dft.symm_apply_apply Φ]
    rw [invDFT_apply, smul_eq_mul]
    simp only [smul_eq_mul, mul_comm (stdAddChar _)]
  -- the Bernoulli function at a rational point is the rational value of the polynomial
  have hB (j : ZMod N) : (bernoulliFun k (j.val / (N : ℝ)) : ℂ) =
      (((Polynomial.bernoulli k).eval ((j.val : ℚ) / N) : ℚ) : ℂ) := by
    rw [← Rat.cast_natCast j.val, ← Rat.cast_natCast N, ← Rat.cast_div,
      TauCeti.bernoulliFun_ratCast]
    simp
  have hs (j : ZMod N) :=
    (hasSum_one_div_pow_mul_fourier_mul_bernoulliFun hk (val_div_natCast_mem_Icc j)).mul_left
      ((N : ℂ)⁻¹ * 𝓕 Φ j)
  convert hasSum_sum (s := Finset.univ) fun j _ ↦ hs j using 1
  · ext n
    rw [hinv n, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fourier_val_div_eq_stdAddChar, zpow_neg, zpow_natCast, one_div]
    ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hB]
    field_simp

end ZMod
