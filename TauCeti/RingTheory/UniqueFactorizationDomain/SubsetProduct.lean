/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Radical.Basic
import Mathlib.Algebra.BigOperators.Associated
public import Backport.Patch.Mathlib.Algebra.Squarefree.Basic


/-!
In a unique factorization monoid whose only unit is `1`, the passage from a finite set `S` of
primes to the product `∏ p ∈ S, p` loses no information: the normalized factors of the product
are exactly the elements of `S`, distinct sets of primes have distinct products, and the divisors
of the product are exactly the products of the subsets of `S`. The last two facts need only a
cancellative monoid with zero whose only unit is `1`, not unique factorization.

These are the facts that turn a divisibility statement about a product of distinct primes into a
statement about subsets of the set of factors. The hypothesis on the units is what makes the
conclusions equalities rather than statements up to associates; the motivating example is the
multiplicative monoid of ideals of a Dedekind domain.

For products of powers no hypothesis on the units is needed. The normalized factors of
`∏ p ∈ S, p ^ e p`, for a finite set `S` of normalized irreducible elements, are the `p ∈ S`, each
`e p` times (`TauCeti.normalizedFactors_finset_prod_pow`,
`TauCeti.count_normalizedFactors_finset_prod_pow`). Conversely, a nonzero normalized element is the
product of its normalized factors with their multiplicities, over any finite set that contains
them (`TauCeti.finset_prod_pow_count_normalizedFactors`).

Without the hypothesis on the units, the product of the prime factors of `a` satisfying an
associate-invariant predicate `s` is divisible by exactly the primes dividing `a` that satisfy
`s` (`prime_dvd_prod_filter_primeFactors_iff`). This is how one builds an element with
prescribed prime divisors among those of `a`.
-/

public section

namespace TauCeti

open UniqueFactorizationMonoid

variable {α : Type*} [CommMonoidWithZero α] [NormalizationMonoid α] [UniqueFactorizationMonoid α]

section UniqueUnits

variable [Subsingleton αˣ] {S T : Finset α}

end UniqueUnits

section ProdPow

variable {S : Finset α}

end ProdPow

section StrongNormalization

variable {α : Type*} [CommMonoidWithZero α] [StrongNormalizationMonoid α]
  [UniqueFactorizationMonoid α] [DecidableEq α]

end StrongNormalization

section UniqueUnitsCancel

variable {α : Type*} [CommMonoidWithZero α] [IsCancelMulZero α] [Subsingleton αˣ] {S T : Finset α}

end UniqueUnitsCancel

/-- A prime divides the product of the prime factors of `a ≠ 0` satisfying an
associate-invariant predicate `s` exactly when it divides `a` and satisfies `s`. -/
theorem prime_dvd_prod_filter_primeFactors_iff {a p : α} (ha : a ≠ 0) (hp : Prime p)
    (s : α → Prop) [DecidablePred s] (hs : ∀ {q r : α}, Associated q r → (s q ↔ s r)) :
    p ∣ ∏ q ∈ (primeFactors a).filter s, q ↔ p ∣ a ∧ s p := by
  rw [hp.dvd_finsetProd_iff]
  constructor
  · rintro ⟨q, hq, hpq⟩
    rw [Finset.mem_filter, mem_primeFactors] at hq
    exact ⟨hpq.trans (dvd_of_mem_normalizedFactors hq.1),
      (hs (hp.associated_of_dvd (prime_of_normalized_factor q hq.1) hpq)).mpr hq.2⟩
  · rintro ⟨hpa, hsp⟩
    obtain ⟨q, hq, hpq⟩ := exists_mem_normalizedFactors_of_dvd ha hp.irreducible hpa
    exact ⟨q, Finset.mem_filter.mpr ⟨mem_primeFactors.mpr hq, (hs hpq).mp hsp⟩, hpq.dvd⟩

end TauCeti
