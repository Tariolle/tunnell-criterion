/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Order.Directed
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Ring.Nat
import TauCeti.Data.Nat.Carry
import Mathlib.Data.Nat.Periodic
public import Backport.Patch.Mathlib.Algebra.Ring.Prod
public import Backport.Patch.Mathlib.GroupTheory.Index


/-!
* `TauCeti.pow_eq_pow_of_modEq_of_pow_add_eq`: if `a ^ (i + q) = a ^ i`, then `a ^ m = a ^ n`
  whenever `m, n ≥ i` and `m ≡ n [MOD q]`.
* `TauCeti.pow_eq_pow_of_pow_succ_eq_pow`: if `a ^ (n + 1) = a ^ n` then `a ^ k = a ^ n` for all
  `k ≥ n`.
* `TauCeti.pow_pow_eq_self_of_pow_sq_eq_self`: if `a ^ (q ^ 2) = a` then `(a ^ q) ^ q = a`.
* `TauCeti.pow_pow_eq_self`: if `a ^ q = a`, then `a ^ q ^ k = a` for every `k : ℕ`.
* `TauCeti.pow_eq_self_of_pow_sub_one_eq_one`: if `n ≠ 0` and `a ^ (n - 1) = 1`, then `a ^ n = a`.
* `TauCeti.pow_eq_one_or_pow_eq_self_of_sq_eq_one`: if `x ^ 2 = 1`, every power of `x` is `1`
  or `x`.
* `TauCeti.mul_zpow_mul_mul_zpow`: in a commutative group, integer powers of monomials
  `a ^ i * b ^ j` multiply by adding their exponent vectors.
* `TauCeti.mul_pow_mul_eq_pow_succ_mul_pow`: in a commutative monoid, a natural power of a product
  times the first factor gives consecutive monomial exponents.
* `TauCeti.eq_mul_zpow_sub_iff_mul_zpow_eq`: in a group, `a = b * h ^ (n - m)` if and only if
  `a * h ^ m = b * h ^ n`.
* `TauCeti.pow_mul_mul_pow_mul_eq`: the carry of `Nat.add_eq_mod_add_carry`, read in the
  powers of an `n`-th root of `a`.
* `TauCeti.pow_two_pow_of_odd` and `TauCeti.nsmul_two_nsmul_of_odd`: for odd `n`, raising to the
  power `(n + 1) / 2` inverts squaring on elements killed by `n`.
* `TauCeti.directed_dvd_pow`: the powers of an element form a directed family for divisibility.
* `Function.Surjective.surjective_pow`: a surjective multiplicative map preserves surjectivity of
  the `n`-th power map.
-/

public section

namespace TauCeti

variable {M : Type*} [Monoid M] {a : M} {q : ℕ}

/-- If `a ^ q = a`, then `a ^ q ^ k = a` for every `k : ℕ`. -/
theorem pow_pow_eq_self (ha : a ^ q = a) (k : ℕ) : a ^ q ^ k = a := by
  have h := Function.IsFixedPt.iterate (f := (· ^ q)) ha k
  rwa [pow_iterate, Function.IsFixedPt] at h

/-- If `n ≠ 0` and `a ^ (n - 1) = 1`, then `a ^ n = a`. -/
theorem pow_eq_self_of_pow_sub_one_eq_one {n : ℕ} (hn : n ≠ 0) (ha : a ^ (n - 1) = 1) :
    a ^ n = a := by
  rw [← pow_sub_one_mul hn, ha, one_mul]

end TauCeti
