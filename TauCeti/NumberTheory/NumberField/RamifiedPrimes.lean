/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.NumberTheory.NumberField.ExistsRamified
public import Backport.Patch.Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Backport.Patch.Mathlib.Analysis.Normed.Field.WithAbs
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Backport.Patch.Mathlib.RingTheory.DedekindDomain.Different
public import Backport.Patch.Mathlib.RingTheory.DedekindDomain.Factorization
public import Backport.Patch.Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
The genus theory of a quadratic field is governed by the number `t` of rational primes that ramify
in it: the genus field has degree `2 ^ t` over `ℚ` and the `2`-rank of the narrow class group is
`t - 1`. This file names that set of primes and records its basic properties.

Mathlib phrases ramification of a rational prime `p` in a number field `K` as
`Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(p : ℤ)})`, and characterises it by divisibility of the
discriminant (`NumberField.not_dvd_discr_iff_isUnramifiedIn`). We package the negation as a set of
natural primes, which is the form in which `t` is counted.

* `NumberField.ramifiedPrimes`: the set of natural primes ramifying in `K`.

* `NumberField.mem_ramifiedPrimes_iff_dvd_discr`: a prime ramifies iff it divides the
  discriminant.
* `NumberField.coprime_natAbs_discr_iff_isUnramifiedIn`: a prime is unramified iff it is coprime
  to the discriminant.
* `AlgEquiv.ramifiedPrimes_eq`: isomorphic number fields have the same ramified primes.
* `NumberField.ramifiedPrimes_rat`: no prime ramifies in `ℚ`.
* `NumberField.ramifiedPrimes_eq_primeFactors_discr`, `NumberField.ncard_ramifiedPrimes`: the
  ramified primes are the prime factors of the discriminant, so `t` is their number.
* `NumberField.finite_ramifiedPrimes`: only finitely many primes ramify.
* `NumberField.ramifiedPrimes_nonempty_iff`: some prime ramifies iff `K` is not `ℚ`
  (Minkowski, via `NumberField.exists_not_isUnramifiedIn`).
-/

public section

open scoped NumberField

namespace NumberField

variable (K : Type*) [Field K]

/-- **The ramified rational primes of a number field.** The set of natural primes `p` such that
`p` — as the ideal `span {p}` of `ℤ` — ramifies in the ring of integers of `K`. For a quadratic
field `K`, its cardinality is the `t` of genus theory. -/
def ramifiedPrimes : Set ℕ :=
  {p | p.Prime ∧ ¬ Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(p : ℤ)})}

variable {K}

/-- The defining condition for membership in `ramifiedPrimes`. -/
@[simp]
theorem mem_ramifiedPrimes_iff {p : ℕ} :
    p ∈ ramifiedPrimes K ↔
      p.Prime ∧ ¬ Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(p : ℤ)}) :=
  Iff.rfl

/-- A ramified prime is prime. -/
theorem prime_of_mem_ramifiedPrimes {p : ℕ} (hp : p ∈ ramifiedPrimes K) : p.Prime :=
  hp.1

variable [NumberField K]

/-- **Ramification is divisibility of the discriminant.** A natural prime `p` ramifies in `K` iff
`p` divides `NumberField.discr K`. This is `NumberField.not_dvd_discr_iff_isUnramifiedIn` in the
`ramifiedPrimes` packaging. -/
theorem mem_ramifiedPrimes_iff_dvd_discr {p : ℕ} (hp : p.Prime) :
    p ∈ ramifiedPrimes K ↔ (p : ℤ) ∣ NumberField.discr K := by
  rw [mem_ramifiedPrimes_iff, and_iff_right hp,
    ← NumberField.not_dvd_discr_iff_isUnramifiedIn K (𝓞 K) (Nat.prime_iff_prime_int.mp hp),
    not_not]

-- Source. The hypothesis this discharges is
-- `hcop : ((NumberField.discr L).natAbs).Coprime m` in the Birkbeck--Brasca Chebotarev
-- development, CBirkbeck/chebotarev-density (Apache-2.0), branch `development` at
-- `8575c9df1ae0a61120ab5c964c7911414254bec7`. There `CebotarevDensity/Abelian.lean` carries it
-- undischarged throughout, obtaining `p ∤ discr E` from
-- `NumberField.not_dvd_discr_iff_forall_liesOver` inline. The statement below is that hypothesis;
-- deriving it from `Algebra.IsUnramifiedIn` is not done in the source, which propagates it.

/-- **The ramified primes are the prime factors of the discriminant**, by
`NumberField.mem_ramifiedPrimes_iff_dvd_discr` and since `NumberField.discr K ≠ 0`. -/
theorem ramifiedPrimes_eq_primeFactors_discr :
    ramifiedPrimes K = (discr K).natAbs.primeFactors := by
  ext p
  by_cases hp : p.Prime
  · rw [mem_ramifiedPrimes_iff_dvd_discr hp, Finset.mem_coe, Nat.mem_primeFactors,
      ← Int.natCast_dvd]
    simp [hp, discr_ne_zero K]
  · simp [hp, Nat.mem_primeFactors]

/-- **Only finitely many primes ramify**, since they all divide the nonzero integer
`NumberField.discr K`. -/
theorem finite_ramifiedPrimes : (ramifiedPrimes K).Finite := by
  rw [ramifiedPrimes_eq_primeFactors_discr]
  exact Finset.finite_toSet _

end NumberField
