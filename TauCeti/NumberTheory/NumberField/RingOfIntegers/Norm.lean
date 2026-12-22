/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Norm.Basic
public import Backport.Patch.Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Backport.Patch.Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Backport.Patch.Mathlib.RingTheory.Trace.Basic
public import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
The norm `N(α) = Algebra.norm ℚ α` of a nonzero algebraic integer `α` is a nonzero integer, so
`1 ≤ |N(α)|`. The norm of a rational integer `m` is `m ^ [K : ℚ]`, so divisibility between
rational integers is the same in `𝓞 K` as in `ℤ`; in particular `𝓞 K / n 𝓞 K` has
characteristic `n` (see `TauCeti.NumberTheory.NumberField.RingOfIntegers.IntCast`).

Divisibility of `a ∈ 𝓞 K` by `(m : 𝓞 K) ^ e` gives `m ^ (finrank ℚ K * e) ∣ Algebra.norm ℤ a`,
the number-field case of `Algebra.pow_finrank_mul_dvd_norm_of_algebraMap_pow_dvd`. The absolute
value of the norm is the product of the absolute values of the complex conjugates, so bounds
`‖σ a‖ ≤ C σ` give `|N(a)| ≤ ∏ σ, C σ`. Finitely many prime powers `p ^ e p` dividing the nonzero
integer `N(a)` give `∑ p ∈ P, e p * log p ≤ log |N(a)|` (`Int.sum_mul_log_le_log_abs`), so a
nonzero algebraic integer with bounded conjugates bounds such a sum of prime logarithms.

* `NumberField.RingOfIntegers.one_le_abs_norm`: `1 ≤ |N(α)|` for every nonzero `α : 𝓞 K`.
* `NumberField.RingOfIntegers.dvd_natAbs_norm`: every `α : 𝓞 K` divides `|N(α)|`.
* `NumberField.RingOfIntegers.natCard_quotient_span_natCast`:
  `Nat.card (𝓞 K / n 𝓞 K) = n ^ [K : ℚ]`, so `𝓞 K / n 𝓞 K` has `n ^ [K : ℚ]` elements for `n ≠ 0`.
* `NumberField.prod_norm_embedding_eq_abs_norm`: `∏ σ, ‖σ x‖ = |N(x)|` for `x : K`.
* `NumberField.RingOfIntegers.pow_finrank_mul_dvd_norm`: `m ^ (finrank ℚ K * e) ∣ norm ℤ a`
  whenever `(m : 𝓞 K) ^ e ∣ a`.
* `NumberField.abs_norm_le_prod`, `NumberField.abs_norm_le_pow` and their `RingOfIntegers`
  versions: bounds on the norm from bounds on the conjugates.
* `NumberField.RingOfIntegers.absNorm_le_pow_of_mem`: an integral ideal containing a nonzero
  element all of whose conjugates have absolute value at most `C` has norm at most
  `C ^ [K:ℚ]`.
* `NumberField.RingOfIntegers.sum_mul_log_le_finrank_mul_log`: for nonzero `δ ∈ 𝓞 K` with
  conjugates bounded by `C` and `∏ p ∈ P, p ^ e p ∣ norm δ`, `∑ p ∈ P, e p * log p ≤ n * log C`.

* J. S. Milne, *Algebraic Number Theory*, Chapter 2, p. 31 and Corollary 2.20.
* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, §10.2.
-/

public section

open Module
open scoped NumberField

namespace NumberField.RingOfIntegers

variable {K : Type*} [Field K] [NumberField K]

/-- `Nat.card (𝓞 K ⧸ m 𝓞 K) = m ^ [K : ℚ]`: for `m ≠ 0` the quotient of `𝓞 K` by the natural
number `m` has `m ^ [K : ℚ]` elements; for `m = 0` the quotient is infinite and both sides are
`0`. This is `Ideal.absNorm_span_natCast` with the rank of `𝓞 K` over `ℤ` written as
`[K : ℚ]`. -/
theorem natCard_quotient_span_natCast (m : ℕ) :
    Nat.card (𝓞 K ⧸ Ideal.span {(m : 𝓞 K)}) = m ^ finrank ℚ K := by
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, Ideal.absNorm_span_natCast,
    RingOfIntegers.rank]

end NumberField.RingOfIntegers

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

namespace RingOfIntegers

end RingOfIntegers

end NumberField
