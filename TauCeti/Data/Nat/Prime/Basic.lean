/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Prime.Basic
public import Backport.Patch.Mathlib.Algebra.Ring.Parity


/-!
gcd and lcm with a multiple by a prime

Mathlib's `Nat.Primes` is the subtype of prime natural numbers. Much of the prime-indexed API
(`ZMod p` as a field, the `p`-adic integers `ℤ_[p]`, Sylow theory) takes its prime as a natural
number `p : ℕ` together with an instance `[Fact p.Prime]`, so a family indexed by `Nat.Primes`, such
as `∀ p : Nat.Primes, ℤ_[p]`, can only be written once the primality of `(p : ℕ)` is available to
instance search. Mathlib supplies it only as a local instance
(`Mathlib/NumberTheory/Padics/HeightOneSpectrum.lean`); this module makes it global.

Arguments that treat the primes `2` and `3` separately, as for Weierstrass equations, need the
complementary fact that every other prime, that is, every prime `p ≥ 5`, does not divide `6`.
Dually, the only prime that a prime `p` divides is `p` itself, so the primes divisible by `p`
form the set `{p}`.

If `n ∣ m` but `q * n ∤ m` for a prime `q`, then `m` and `n` have the same `q`-part, hence so do
`q * m` and `q * n`; this pins down the gcd and lcm of `m` and `q * n`, which are used to compare
a level `q * n` with a multiple `q * m` of the same `q`-part, as for congruence subgroups.

For coprime natural bases `b ≤ a`, a prime dividing `a ^ n - b ^ n` with `n > 0` divides
neither base; this ensures that their ratio modulo the prime is a unit.

* `Nat.Primes.instFactPrime`: for `p : Nat.Primes`, the instance `Fact (p : ℕ).Prime`.
* `Nat.Prime.not_dvd_six_of_five_le`: a prime `p ≥ 5` does not divide `6`.
* `Nat.Prime.prime_and_dvd_iff_eq`: the only prime divisible by a prime `p` is `p` itself.
* `Nat.Prime.gcd_mul_eq_of_dvd_of_not_mul_dvd`, `Nat.Prime.lcm_mul_eq_of_dvd_of_not_mul_dvd`:
  if `n ∣ m` and `q * n ∤ m`, then `gcd m (q * n) = n` and `lcm m (q * n) = q * m`.
* `Nat.Prime.dvd_gcd_of_dvd_pow_sub_pow_of_dvd_mul`: a prime dividing both
  `a ^ n - b ^ n` and `a * b`, with `b ≤ a` and `n > 0`, divides `a.gcd b`.
* `Nat.Coprime.not_dvd_mul_of_dvd_pow_sub_pow`: for coprime natural bases `b ≤ a`, prime
  divisors of `a ^ n - b ^ n` with `n > 0` do not divide the product of the bases.
-/

public section

/-- A prime, as an element of the subtype `Nat.Primes`, is prime: the `Fact` instance under which
the prime-indexed API, for instance the `p`-adic integers `ℤ_[p]`, can be used for `p : Nat.Primes`.
-/
instance Nat.Primes.instFactPrime (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.property⟩

namespace Nat

end Nat
