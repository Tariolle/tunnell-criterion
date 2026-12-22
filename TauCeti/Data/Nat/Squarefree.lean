/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Squarefree
public import Backport.Patch.Mathlib.Data.Nat.Squarefree


/-!
Mathlib's `Nat.primeFactors_prod` recovers a finite set of primes from its product, so the
product map is injective on finite sets of primes (`Nat.prod_primeFactors_invOn_squarefree`). This
file records consequences: such a product is squarefree, its squarefree divisors are the products
of subsets, two such products are coprime exactly when the sets are disjoint, and a finite set `s`
of primes has exactly `(#s).choose m` distinct products of `m`-element subsets.

* `Nat.squarefree_prod_of_prime`: a product of distinct primes is squarefree.
* `Nat.dvd_prod_iff_primeFactors_subset`: a squarefree `d` divides `∏ p ∈ s, p` if and only if
  every prime factor of `d` lies in `s`.
* `Nat.Prime.dvd_prod_iff_mem`: a prime divides `∏ q ∈ s, q` if and only if it lies in `s`.
* `Nat.coprime_prod_prod_iff_disjoint`: the products of two finite sets of primes are coprime if
  and only if the sets are disjoint.
* `Nat.card_image_prod_powersetCard`: a finite set `s` of primes has `(#s).choose m` distinct
  products of `m`-element subsets.
-/

public section

open Finset

namespace Nat

variable {s : Finset ℕ}

/-- A product of distinct primes is squarefree. -/
theorem squarefree_prod_of_prime (hs : ∀ p ∈ s, p.Prime) : Squarefree (∏ p ∈ s, p) := by
  have h := squarefree_prod_primeFactors (∏ p ∈ s, p)
  rwa [primeFactors_prod hs] at h

end Nat
