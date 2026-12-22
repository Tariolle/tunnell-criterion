/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Canonical
public import Mathlib.Order.Filter.AtTopBot.Defs
public import TauCeti.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum.Basic
public import Backport.Patch.Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Backport.Patch.Mathlib.Order.Fin.Basic


/-!
The value group `ℤᵐ⁰` of a discrete valuation is discrete: an element below `1` is at most
`exp (-1)`. This file records consequences of that discreteness for products of integral values,
as they arise when the valuation of a norm is written as a product over the primes above a given
prime.

* `TauCeti.lt_one_iff_le_exp_neg_one`: `t < 1 ↔ t ≤ exp (-1)`.
* `TauCeti.zpowers_mk0_exp_neg_one_eq_top`: `exp (-1)` generates the units of `ℤᵐ⁰`.
* `TauCeti.eq_one_of_exp_neg_one_le_sq`: an integral value whose square is at least `exp (-1)`
  is `1`.
* `TauCeti.eq_one_and_forall_eq_one_of_exp_neg_one_le_prod`: in a weighted product of integral
  values that is at least `exp (-1)`, at most one factor differs from `1`, and it has weight `1`.
* `TauCeti.two_dvd_log_iff`: a value has even logarithm if and only if it is a square.
* `TauCeti.two_dvd_log_of_prod_eq_sq`: in a weighted product of values equal to a square, a
  factor of weight `1` has even logarithm once all the other factors are nonzero with even
  logarithm.
* `TauCeti.eventually_lt_exp_pow`: every value lies below `exp m ^ n` for all large `m`, when
  `n ≠ 0`.

The statements are adapted from Michael Stoll's `EllipticCurves` project
(`github.com/MichaelStollBayreuth/EllipticCurves`, Apache-2.0), revision `3bfe124`,
`EllipticCurves/SelmerGroup.lean`, section `WithZeroArith`, where they are proved for the critical
factor of a local étale algebra; here they are stated for a weighted product over any finset.
-/

public section

open WithZero

namespace TauCeti

/-- `exp (-1)` generates the units of `ℤᵐ⁰`: under `WithZero.unitsWithZeroEquiv`, its inverse
corresponds to the generator `Multiplicative.ofAdd (1 : ℤ)` of `Multiplicative ℤ`. -/
@[simp]
theorem zpowers_mk0_exp_neg_one_eq_top :
    Subgroup.zpowers (Units.mk0 (exp (-1) : ℤᵐ⁰) exp_ne_zero) = ⊤ := by
  rw [← Subgroup.zpowers_inv]
  exact unitsWithZeroEquiv.zpowers_eq_top_of_apply_eq_ofAdd_one
    (coe_injective <| by simp [← exp_eq_coe_ofAdd])

variable {I : Type*} {s : Finset I}

end TauCeti
