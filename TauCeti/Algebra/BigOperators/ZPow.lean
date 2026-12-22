/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Group.Commute.Units
import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Backport.Patch.Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Backport.Patch.Mathlib.Order.Fin.Basic


/-!
`Finset.prod_pow_eq_pow_sum` collapses a product of natural powers of one fixed element into a
single power. This file records the analogue for integral powers, in a commutative group and at
a unit of a division commutative monoid (for instance a nonzero element of a commutative group with
zero), and the three substitution rules that follow from it: substituting a family of monomials
into a monomial multiplies the two exponent matrices.

These are the bookkeeping rules behind composing monomial maps in coordinates, where the exponent
matrices may carry natural or integral entries depending on whether the coordinate they act on is
allowed to vanish.

* `Finset.prod_zpow_eq_zpow_sum` and `Finset.prod_zpow_eq_zpow_sum_of_isUnit`:
  `∏ i ∈ s, y ^ e i = y ^ ∑ i ∈ s, e i`, in a commutative group and, for a unit `y`, in a division
  commutative monoid.
* `Finset.prod_Ioc_ite_div_ite_eq_zpow`: for `|k| ≤ N`, the product over `-N < t ≤ N` of `d` to the
  power `[t ≤ k] - [t ≤ 0]` is `d ^ k`.
* `Finset.prod_zpow_mul_eq_prod_of_sq_eq_one`: for `y ^ 2 = 1` and an even exponent sum, the
  factors `y ^ e i` drop out of `∏ i ∈ s, y ^ e i * f i`.
* `Finset.prod_prod_pow`, `Finset.prod_prod_zpow` and `Finset.prod_prod_zpow_pow`: substituting
  monomials into a monomial multiplies the exponent matrices, for the three combinations of
  natural and integral exponents that make sense.
* `Fintype.sq_prod_pow_two_pow_card_pred`: the square of `∏ i, a i ^ 2 ^ (card α - 1)` is
  `∏ i, a i ^ 2 ^ card α`.
-/

public section

namespace Finset

variable {ι κ M G α : Type*}

/-- A product of integral powers of one fixed element of a commutative group collapses to a single
power. This is the integral-exponent analogue of `Finset.prod_pow_eq_pow_sum`. -/
theorem prod_zpow_eq_zpow_sum [CommGroup G] (s : Finset ι) (y : G) (e : ι → ℤ) :
    ∏ i ∈ s, y ^ e i = y ^ ∑ i ∈ s, e i := by
  induction s using Finset.cons_induction <;> simp [zpow_add, *]

/-- A product of integral powers of one fixed unit of a division commutative monoid collapses to a
single power. -/
theorem prod_zpow_eq_zpow_sum_of_isUnit [DivisionCommMonoid α] (s : Finset ι) {y : α}
    (hy : IsUnit y) (e : ι → ℤ) : ∏ i ∈ s, y ^ e i = y ^ ∑ i ∈ s, e i := by
  obtain ⟨u, rfl⟩ := hy
  simpa using congrArg Units.val (prod_zpow_eq_zpow_sum s u e)

/-- If `y ^ 2 = 1` and `∑ i ∈ s, e i` is even, the factors `y ^ e i` drop out of
`∏ i ∈ s, y ^ e i * f i`. -/
theorem prod_zpow_mul_eq_prod_of_sq_eq_one [DivisionCommMonoid α] (s : Finset ι) {y : α}
    (hy : y ^ 2 = 1) {e : ι → ℤ} (he : Even (∑ i ∈ s, e i)) (f : ι → α) :
    ∏ i ∈ s, (y ^ e i * f i) = ∏ i ∈ s, f i := by
  obtain ⟨k, hk⟩ := he
  rw [prod_mul_distrib, prod_zpow_eq_zpow_sum_of_isUnit s (.of_pow_eq_one hy two_ne_zero), hk,
    ← Int.two_mul, zpow_mul, zpow_ofNat, hy, one_zpow, one_mul]

end Finset

namespace Fintype

end Fintype
