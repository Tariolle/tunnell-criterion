/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.Basic.Real.Basic
public import Backport.Patch.Mathlib.Algebra.Algebra.Hom
public import Backport.Patch.Mathlib.Algebra.Polynomial.Degree.TrailingDegree


/-!
For a nonarchimedean function `f` on a ring, with values in a linearly ordered type, that is
invariant under negation, such as a valuation or a nonarchimedean absolute value or ring seminorm,
the leading term of a polynomial `p` dominates its value at `t` as soon as it dominates each lower
term: `f (p.eval t) = f (leadingCoeff p * t ^ natDegree p)`
(`IsNonarchimedean.apply_eval_eq_leadingCoeff_mul_pow`). This is the polynomial evaluation form of
Mathlib's `IsNonarchimedean.apply_sum_eq_of_lt`, applied to `p.eval t = ∑ i ≤ d, aᵢ tⁱ`.

More generally, a term `aₖ tᵏ` of any index that dominates every other term of index at most
`natDegree p` gives the value: `f (p.eval t) = f (p.coeff k * t ^ k)`
(`IsNonarchimedean.apply_eval_eq_coeff_mul_pow`).

Let `f` be a nonnegative, submultiplicative, power-multiplicative and nonarchimedean function on a
nontrivial ring `R`, with values in a linearly ordered monoid with zero in which multiplication
on the right by a positive element is strictly monotone, such as a nonarchimedean
power-multiplicative ring seminorm or a valuation. If `x : R` is a root of a monic polynomial
`p = X ^ d + ∑_{i < d} aᵢ X ^ i` over `R` itself, then some `i < d` satisfies
`f x ^ (d - i) ≤ f aᵢ` (`Polynomial.Monic.exists_apply_pow_le_apply_coeff_of_eval_eq_zero`).
Otherwise `f (aᵢ xⁱ) < f (xᵈ)` for every `i < d`. As `f (-a) = f a` (`IsPowMul.map_neg_eq_map`), the
leading-term criterion then gives `f 0 = f (p.eval x) = f (xᵈ)`, contradicting
`f 0 ≤ f a₀ < f (xᵈ)`, where the first inequality is the nonarchimedean inequality for `a₀ + -a₀`.

Applied to the equation of integrality mapped into an `R`-algebra, the root bound shows that such
an `f` which is at most `1` on the image of `R` is at most `1` on every element integral over `R`
(`IsNonarchimedean.apply_le_one_of_isIntegral_of_isPowMul`). This is the common argument behind
the bounds for nonarchimedean absolute values (`IsNonarchimedean.apply_le_one_of_isIntegral`) and
for power-multiplicative ultrametric seminorms (`IsUltrametricDist.norm_le_one_of_isIntegral`).

For real-valued `f` with `f 0 = 0`, taking `(d - i)`-th roots gives the root bound
`Polynomial.Monic.apply_le_iSup_apply_coeff_rpow_of_eval_eq_zero` over every ring, in
`TauCeti.Analysis.Normed.Unbundled.RootBound`.

The root bound is the form, for a function on a ring and roots in that ring, of the bound of the
norm of a root by the spectral value of a polynomial ([BGR] §3.1.2, Proposition 1(1)), which
Mathlib has as `norm_root_le_spectralValue` for coefficients in a normed field and roots in a
normed algebra over it. The argument, that otherwise the leading term would dominate, is the same.

* [Bosch, Güntzer, Remmert, *Non-Archimedean Analysis*][bosch-guntzer-remmert], §3.1.2
  (Proposition 1).
-/

public section

open Polynomial

/-- **The leading term of a polynomial dominates its value when it dominates each lower term**:
for a nonarchimedean function `f` on a ring, with values in a linearly ordered type, that is
invariant under negation, if
`f (p.coeff i * t ^ i) < f (leadingCoeff p * t ^ natDegree p)` for every `i < natDegree p`, then
`f (p.eval t) = f (leadingCoeff p * t ^ natDegree p)`. This is the polynomial evaluation form of
Mathlib's `IsNonarchimedean.apply_sum_eq_of_lt`. -/
theorem IsNonarchimedean.apply_eval_eq_leadingCoeff_mul_pow {R Γ : Type*} [Ring R]
    [LinearOrder Γ] {f : R → Γ} (hf_na : IsNonarchimedean f) (hf_neg : ∀ a, f (-a) = f a)
    {p : R[X]} {t : R}
    (hp : ∀ i < p.natDegree, f (p.coeff i * t ^ i) < f (p.leadingCoeff * t ^ p.natDegree)) :
    f (p.eval t) = f (p.leadingCoeff * t ^ p.natDegree) := by
  rw [← coeff_natDegree] at hp ⊢
  rw [eval_eq_sum_range]
  exact hf_na.apply_sum_eq_of_lt _ hf_neg (Finset.self_mem_range_succ _) fun j hj hjd ↦
    hp j ((Finset.mem_range_succ_iff.mp hj).lt_of_ne hjd)

namespace Polynomial.Monic

variable {R Γ : Type*} [Ring R] [MonoidWithZero Γ] [LinearOrder Γ] [MulPosStrictMono Γ]
  {f : R → Γ} {p : R[X]} {x : R}

end Polynomial.Monic

namespace IsNonarchimedean

variable {R F Γ : Type*} [CommRing R] [Ring F] [Algebra R F] [MonoidWithZero Γ] [LinearOrder Γ]
  [ZeroLEOneClass Γ] [PosMulMono Γ] [MulPosStrictMono Γ] {f : F → Γ}

end IsNonarchimedean
