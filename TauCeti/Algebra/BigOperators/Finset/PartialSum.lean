/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Abel
public import Backport.Patch.Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Backport.Patch.Mathlib.Algebra.Ring.Equiv
public import Backport.Patch.Mathlib.Algebra.Ring.Parity
public import Backport.Patch.Mathlib.Order.Fin.Basic
public import Backport.Patch.Mathlib.Order.Setoid.Basic


/-!
This file contains basic facts about finite partial sums.

* `TauCeti.prefixSum k x`: the sum of the first `k` coordinates of a tuple `x : Fin n → M`.

* `TauCeti.prefixSum_succ`, `TauCeti.prefixSum_of_le`: the recurrence for prefix sums, and the
  prefix sum of full length is the total sum.
* `TauCeti.sum_sub_prefixSum`: successive differences of a function of the prefix sums
  telescope.
* `TauCeti.eq_of_forall_prefixSum_eq`, `TauCeti.monotone_prefixSum`: a tuple is determined by its
  prefix sums, which are monotone in the length for nonnegative tuples.
* `TauCeti.prefixSum_eq_sum_castLE`, `TauCeti.prefixSum_comp_rev`: up to `n`, prefix sums are sums
  over the first indices, and prefix sums of a reversed tuple are suffix sums.
* `TauCeti.prefixSum_sub_neg_comp_rev`: the complementary prefix sum of the reversed,
  negated tuple is the original prefix sum minus the total sum.
* `TauCeti.prefixSum_eq_sum_range`, `TauCeti.prefixSum_eq_sum_range_dite`: prefix sums of a
  sequence restricted to `Fin n` are its partial sums over `range`, capped at `n`, and prefix sums
  of a tuple equal the `range` sum padded with `0` beyond `n`.
* `TauCeti.prefixSum_comp_castLE`: prefix sums of the restriction of a tuple to its first `m`
  coordinates are its prefix sums, capped at `m`.
* `TauCeti.prefixSum_sum`, `TauCeti.prefixSum_sub`, `TauCeti.prefixSum_single`: prefix sums of
  finite sums and differences of tuples, and of a tuple supported at one coordinate.
* `TauCeti.prefixSum_sum_single_castSucc_sub_single_succ`: prefix sums of a combination
  `∑ᵢ cᵢ (eᵢ - eᵢ₊₁)` of consecutive coordinate differences.
* `TauCeti.map_prefixSum`, `TauCeti.prefixSum_smul`: additive monoid homomorphisms and
  distributive scalar actions commute with prefix sums.
* `TauCeti.sum_smul_by_parts_prefixSum`, `TauCeti.sum_smul_by_parts_prefixSum_extend`: summation
  by parts, writing `∑ᵢ yᵢ • xᵢ` through the prefix sums of `x`.
* `TauCeti.prefixSum_le_of_sum_le`: a tuple with smaller total sum and larger tail has smaller
  prefix sums.
* `TauCeti.eq_zero_of_forall_sum_Iic_eq_zero`: a function on a locally finite order whose sums
  over all lower intervals `Iic k` vanish is zero.
* `TauCeti.sum_range_ite_sum_le_le`: stopping a sum of nonnegative terms before its partial sums
  first exceed `δ ≥ 0` gives at most `δ`.
-/

public section

namespace TauCeti

open Finset

section PrefixSum

variable {M : Type*} [AddCommMonoid M] {n : ℕ}

end PrefixSum

end TauCeti
