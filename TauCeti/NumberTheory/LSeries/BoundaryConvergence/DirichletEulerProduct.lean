/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LSeries.BoundaryConvergence.Endpoint
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
public import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.PNat.Basic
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
For a nontrivial Dirichlet character `χ` of positive level, the ordered partial sums
`∑ n ∈ Icc 1 K, χ n / n` of its Dirichlet series converge to `L(χ, 1)`
(`DirichletCharacter.tendsto_sum_Icc_div_LFunction_one`). This is the bounded Tauberian theorem
`TauCeti.LSeries.boundedDirichlet_tendsto_ordered_at_one` applied to the coefficients `χ n`,
which have norm at most `1`, and to `L(χ, s)`, which is entire because `χ ≠ 1`.

Similarly, the finite Euler products
`∏ p ≤ B, (1 - χ p / p)⁻¹` over the primes up to `B` converge to `L(χ, 1)` as `B → ∞`
(`DirichletCharacter.tendsto_prod_primesLE_inv_LFunction_one`). Deleting the factors at a finite
set `S` of primes multiplies the limit by `∏ p ∈ S, (1 - χ p / p)`. Mathlib's
`DirichletCharacter.LSeries_eulerProduct` is the corresponding statement on the half-plane
`1 < re s`, where the Euler product converges absolutely; the boundary point `s = 1` needs the
nonvanishing of `L(χ, s)` on the whole line `re s = 1` and a Tauberian argument.

These are limits of ordered cutoffs. At `s = 1` neither the Euler product nor the Dirichlet series
of `χ` converges absolutely, so nothing here asserts an unconditional `HasProd` or `HasSum`, or a
value of the totalized `LSeries` at `1`. Limits along real cutoffs `⌊x⌋₊` follow from
`TauCeti.tendsto_comp_natFloor_iff`.

The proof of the Euler product limit combines three results:
* `DirichletCharacter.exists_differentiableOn_exp_eq_LFunction` continues the logarithm of
  `L(χ, s)`, the `L`-series of the coefficients `DirichletCharacter.eulerLogCoeff χ`, to an open
  neighbourhood of the closed half-plane `1 ≤ re s`;
* the bounded Tauberian theorem `TauCeti.LSeries.boundedDirichlet_tendsto_ordered_at_one` turns
  that continuation into convergence of the ordered sums `∑ n ∈ Icc 1 K, χ.eulerLogCoeff n / n`
  to a logarithm `L` of `L(χ, 1)`;
* `TauCeti.LSeries.tendsto_prod_primesLE_inv_of_tendsto_sum` compares those sums with the
  logarithms of the finite Euler products, which therefore converge to `exp L = L(χ, 1)`.

Conjugating every Euler factor replaces `χ` by `χ⁻¹`, since the values of `χ` on units have norm
`1` (Mathlib's `MulChar.star_apply'`); ordered convergence transports along this with the
conjugated limit (`DirichletCharacter.tendsto_prod_primesLE_filter_notMem_inv_inv_iff`).

* `DirichletCharacter.tendsto_sum_Icc_div_LFunction_one`: the ordered partial sums of the
  Dirichlet series of `χ` converge to `L(χ, 1)`.
* `DirichletCharacter.norm_LFunction_one_sub_sum_Icc_div_le`: if the partial sums of `χ` are at
  most `B`, the partial sum of the Dirichlet series up to `K` is within `2 B / (K + 1)` of
  `L(χ, 1)`, by Abel's inequality `TauCeti.norm_sub_sum_Icc_smul_le_of_tendsto`.
* `DirichletCharacter.exists_tendsto_sum_Icc_eulerLogCoeff_div`: the ordered sums of
  `χ.eulerLogCoeff n / n` converge to a logarithm of `L(χ, 1)`.
* `DirichletCharacter.tendsto_prod_primesLE_inv_LFunction_one`: the ordered Euler product
  converges to `L(χ, 1)`.
* `DirichletCharacter.tendsto_prod_primesLE_filter_notMem_inv_LFunction_one`: the same with the
  factors at a finite set of primes deleted.
* `DirichletCharacter.tendsto_prod_primesLE_filter_notMem_inv_inv_iff`: conjugation of the
  ordered Euler products.
* `DirichletCharacter.exists_tendsto_sum_primesLE_div`: the ordered prime sums
  `∑ p ≤ B, χ p / p` converge to a limit `ℓ` with `exp (ℓ + T) = L(χ, 1)`, where `T` is the
  absolutely convergent higher-prime-power tail. This removes that tail from the ordered sums of
  `χ.eulerLogCoeff n / n` with
  `TauCeti.LSeries.tendsto_sum_Icc_div_iff_tendsto_sum_primesLE_div`.

* D. J. Newman, *Simple analytic proof of the prime number theorem*, Amer. Math. Monthly 87
  (1980), 693–696.
* D. Zagier, *Newman's short proof of the prime number theorem*, Amer. Math. Monthly 104
  (1997), 705–708.
-/

public section

open Filter Finset Complex
open scoped Topology ComplexConjugate

namespace DirichletCharacter

variable {N : ℕ} (χ : DirichletCharacter ℂ N)

/-- **The ordered Dirichlet series of a character at `s = 1`.** For a nontrivial Dirichlet
character `χ` of positive level, the ordered partial sums `∑ n ∈ Icc 1 K, χ n / n` converge to
`L(χ, 1)`. This is a limit of ordered cutoffs: the series `∑ χ n / n` does not converge
absolutely (Mathlib's `DirichletCharacter.not_LSeriesSummable_at_one`), and no unconditional
`HasSum` is asserted. -/
theorem tendsto_sum_Icc_div_LFunction_one [NeZero N] (hχ : χ ≠ 1) :
    Tendsto (fun K : ℕ ↦ ∑ n ∈ Icc 1 K, χ n / (n : ℂ)) atTop (𝓝 (LFunction χ 1)) :=
  TauCeti.LSeries.boundedDirichlet_tendsto_ordered_at_one (fun n _ ↦ χ.norm_le_one n)
    isOpen_univ (Set.subset_univ _) (differentiable_LFunction hχ).differentiableOn
    fun _ hs ↦ χ.LFunction_eq_LSeries hs ▸ (χ.LSeriesSummable_of_one_lt_re hs).LSeriesHasSum

end DirichletCharacter
