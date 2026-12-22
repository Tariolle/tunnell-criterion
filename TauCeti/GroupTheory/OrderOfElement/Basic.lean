/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Nat.Totient
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Prime.Defs
public import Backport.Patch.Mathlib.FieldTheory.IntermediateField.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic


/-!
Let `g` have finite order `n` and let `f` divide `n`. The order of `g ^ k` is `n / gcd n k`, so
`f` divides it exactly when `f * gcd n k` divides `n`. That condition is decided one prime of `f`
at a time: it fails at `p` exactly when `k` is divisible by `p ^ (v_p n - v_p f + 1)`, the room
`n` leaves at `p` after `f`, plus one.

In a finite additive group with one, the cardinality casts to `0`, as Mathlib's
`Nat.cast_card_eq_zero` records, so the cardinality minus one casts to `-1`.

An `n`-th root of unity `x` is determined by its powers `x ^ (n / ℓ ^ v_ℓ(n))` at the primes
`ℓ ∣ n`, the projections of `x` to its `ℓ`-primary parts.

By Euler's theorem, raising an `n`-th root of unity to the power `q ^ φ(n)`, for `q` prime to `n`,
does nothing. In a group of order `N`, every `d`-th power is killed by the
`(N / gcd(N, d))`-th power map, since `d * (N / gcd(N, d))` is a multiple of `N`.

An element squaring to `1` only sees the parity of its exponent, so identities between products
of powers of such elements reduce to congruences modulo `2` between the exponents.

If conjugation by `s` raises an element `t` of finite order to a power `q`, then `q` is
prime to the order of `t`, since conjugation preserves orders, and so `s` normalizes the cyclic
subgroup `⟨t⟩`. This is the finite shadow of a relation `s t s⁻¹ = t ^ q`, such as the one between
Frobenius and tame inertia.

A homomorphism into a commutative monoid has finite order exactly when its values have a common
positive exponent equal to one; the source only needs a multiplication and identity.

The order of the image of `g` in a quotient group `G ⧸ K` divides `n` exactly when `g ^ n` lies
in `K`; for a finite quotient, this is how the iterates of `g` that land in `K` are counted.
In particular `g ^ d ∈ K` for `d` that order. When the image of `g` has finite order, `g ^ d` is
the least positive power of `g` lying in `K`; otherwise `d = 0` and `g ^ d = 1`.

* `MonoidHom.isOfFinOrder_iff_exists_pow_apply_eq_one`: the common-exponent characterization
  of finite order for monoid homomorphisms.
* `MonoidHom.pow_natCard_eq_one`, and its additive counterpart: raising a homomorphism from a
  group into a commutative monoid to `Nat.card G` yields the trivial homomorphism.
* `SemiconjBy.orderOf_eq_of_isRegular`, and its additive counterpart: semiconjugacy by a regular
  (left- and right-cancellative) element preserves multiplicative order in any monoid.
* `IsOfFinOrder.dvd_orderOf_pow_iff`, and its additive counterpart: divisibility of the order of
  a power as non-divisibility of its exponent by a prime power at each prime of `f`.
* `IsConj.orderOf_eq`, and its additive counterpart: conjugate elements of a monoid have the same
  order.
* `Commute.eq_of_mul_eq_mul_of_coprime`: in a commuting factorisation `x = a * u` with
  `a ^ m = 1`, `u ^ n = 1` and `m` prime to `n`, the factor `a` is determined by `x`, since it is
  the power `x ^ k` for `k ≡ 1 [MOD m]`, `k ≡ 0 [MOD n]`.
* `IsCoprime.orderOf_zpow`, and its additive counterpart: an integer exponent coprime to the order
  of `x` preserves it.
* `QuotientGroup.orderOf_mk_dvd_iff_pow_mem`, and its additive counterpart: the order of the
  image of `g` in a quotient `G ⧸ K` divides `n` exactly when `g ^ n ∈ K`.
* `Subgroup.mem_of_pow_mem_of_coprime_index`, and its additive counterpart: a normal subgroup
  contains `g` as soon as it contains a power of `g` with exponent coprime to its index.
* `TauCeti.mem_of_pow_eq_one_of_dvd_natCard_of_not_sq_dvd`: for a prime `p` whose square does not
  divide the order of the group, a normal subgroup of order divisible by `p` contains every
  element whose `p`-th power is `1`.
* `Subgroup.liftClass`, `AddSubgroup.liftClass`: the power `g ^ d` of `g` lying in a normal
  subgroup `K`, where `d` is the order of `g` in `G ⧸ K`; it is the least positive such power when
  `d` is positive, and `1` when the image of `g` has infinite order.
* `TauCeti.natCast_natCard_sub_one_eq_neg_one`: in a finite additive group with one of
  cardinality `q`, the cast of `q - 1` is `-1`, a companion of Mathlib's `Nat.cast_card_eq_zero`.
* `TauCeti.pow_pow_totient_eq_self`: `x ^ q ^ φ(n) = x` whenever `x ^ n = 1` and `q` is prime to
  `n`.
* `TauCeti.exists_le_forall_pow_prime_pow_eq_self_of_coprime`: in a finite group, some power
  `p ^ N`, with `N` as large as we like, fixes every element of order prime to `p`.
* `TauCeti.pow_pow_div_gcd_eq_one`: `(x ^ d) ^ (n / gcd(n, d)) = 1` whenever `x ^ n = 1`, and its
  additive counterpart.
* `TauCeti.eq_one_of_pow_ordCompl_eq_one`, `TauCeti.eq_of_pow_ordCompl_eq`: an element `x` with
  `x ^ n = 1` is determined by its powers `x ^ ordCompl[ℓ] n` at the primes `ℓ ∣ n`.
* `TauCeti.exists_forall_pow_ne_of_not_isOfFinOrder`, and its additive counterpart: an element `H`
  of infinite order has `H ^ k ≠ a` for all large `k`.
* `TauCeti.zpow_injOn_Ico_orderOf`, and its additive counterpart: integer exponents in
  `[0, orderOf x)` give distinct powers of `x`, the integer-exponent form of Mathlib's
  `pow_injOn_Iio_orderOf`.
* `TauCeti.mul_pow_eq_of_sq_eq_one`: in a commutative monoid, exponents of elements squaring to
  `1` only matter modulo `2`.
* `TauCeti.coprime_orderOf_of_mul_mul_inv_eq_pow`,
  `TauCeti.mem_normalizer_zpowers_of_mul_mul_inv_eq_pow`: if `s * t * s⁻¹ = t ^ q` with `t` of
  finite order, then `q` is prime to the order of `t` and `s` normalizes `⟨t⟩`.
-/

public section

namespace SemiconjBy

end SemiconjBy

namespace IsOfFinOrder

variable {G : Type*} [Monoid G]

end IsOfFinOrder

namespace Subgroup

variable {G : Type*} [Group G] (K : Subgroup G) [K.Normal]

end Subgroup

namespace TauCeti

/-- In a finite additive group with one of cardinality `q`, the cast of `q - 1` is `-1`. -/
theorem natCast_natCard_sub_one_eq_neg_one (R : Type*) [AddGroupWithOne R] [Finite R] :
    ((Nat.card R - 1 : ℕ) : R) = -1 := by
  cases subsingleton_or_nontrivial R
  · exact Subsingleton.elim _ _
  have := Fintype.ofFinite R
  rw [Nat.cast_sub Finite.one_lt_card.le, Nat.card_eq_fintype_card, Nat.cast_card_eq_zero,
    Nat.cast_one, zero_sub]

/-- If `x ^ n = 1` in a monoid, then every power `x ^ d` is killed by the `(n / gcd(n, d))`-th
power map: `(x ^ d) ^ (n / gcd(n, d)) = 1`. In a group of order `N` this applies with `n = N`
(Mathlib's `pow_card_eq_one'`). -/
@[to_additive nsmul_nsmul_div_gcd_eq_zero
/-- If `n • x = 0` in an additive monoid, then every multiple `d • x` is killed by multiplication
by `n / gcd(n, d)`: `(n / gcd(n, d)) • d • x = 0`. -/]
theorem pow_pow_div_gcd_eq_one {M : Type*} [Monoid M] {x : M} {n : ℕ} (hx : x ^ n = 1) (d : ℕ) :
    (x ^ d) ^ (n / n.gcd d) = 1 := by
  -- `d * (n / g) = n * (d / g)` with `g = gcd(n, d)` dividing both `n` and `d`.
  rw [← pow_mul, ← Nat.mul_div_assoc _ (Nat.gcd_dvd_left _ _), mul_comm d,
    Nat.mul_div_assoc _ (Nat.gcd_dvd_right _ _), pow_mul, hx, one_pow]

section Conj

variable {G : Type*} [Group G] {s t : G} {q : ℕ}

end Conj

end TauCeti
