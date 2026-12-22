/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.NarrowClassGroup.Finite
public import TauCeti.NumberTheory.NumberField.NarrowClassGroup.TotallyComplex
public import TauCeti.RingTheory.ClassGroup.ElementaryTwoQuotient


/-!
For a number field `K`, genus theory computes the maximal elementary-2 quotient

```text
Cl⁺(K) / Cl⁺(K)²
```

of the narrow class group. This quotient, rather than the ordinary class-group quotient, is the
object whose dimension is `t - 1` for a real quadratic field with `t` ramified rational primes.
For a totally complex field the positivity condition is vacuous, so the narrow and ordinary
elementary-2 quotients are linearly equivalent and their 2-ranks agree.

The underlying construction is the general `TauCeti.ElementaryTwoQuotient`. This file specializes
it to the finite group `NarrowClassGroup K`, records its induced map to
`ClassGroup.ElementaryTwoQuotient (𝓞 K)`, and exposes the rank statements used in genus
theory.

* `NumberField.NarrowClassGroup.ElementaryTwoQuotient`: the quotient
  `Cl⁺(K) / Cl⁺(K)²`.
* `NumberField.NarrowClassGroup.toClassGroupElementaryTwoQuotient`: the surjective linear
  map to `Cl(K) / Cl(K)²` induced by forgetting positivity.
* `NumberField.NarrowClassGroup.twoRank` and
  `NumberField.NarrowClassGroup.card_elementaryTwoQuotient_eq_two_pow_twoRank`: the
  `ZMod 2`-dimension of the quotient, with cardinality `2 ^ twoRank K`.
* `NumberField.NarrowClassGroup.card_eq_two_pow_twoRank_of_classNumber_eq_one`: when the
  ordinary class number is one, the narrow class group is its own elementary-`2` quotient.
* `NumberField.NarrowClassGroup.classGroupTwoRank_le_twoRank`: the ordinary class-group
  2-rank is at most the narrow class-group 2-rank.
* `NumberField.NarrowClassGroup.toClassGroupElementaryTwoQuotientEquiv`: for a totally
  complex field, the linear equivalence with the ordinary class-group quotient.
* `NumberField.NarrowClassGroup.twoRank_eq_classGroupTwoRank_of_injective` and
  `NumberField.NarrowClassGroup.twoRank_eq_classGroupTwoRank`: the narrow and ordinary
  class-group 2-ranks agree whenever forgetting positivity is injective, in particular for a
  totally complex field.

* D. A. Cox, *Primes of the Form x² + ny²*, §6.A.
* F. Lemmermeyer, *Reciprocity Laws: From Euler to Eisenstein*, §2.2.
-/

public section

open NumberField

namespace NumberField.NarrowClassGroup

variable (K : Type*) [Field K] [NumberField K]

/-- **The maximal elementary-2 quotient of the narrow class group**,
`Cl⁺(K) / Cl⁺(K)²`. This is a finite-dimensional vector space over `ZMod 2`. -/
abbrev ElementaryTwoQuotient : Type _ :=
  TauCeti.ElementaryTwoQuotient (NarrowClassGroup K)

/-- **The narrow class-group 2-rank**: the dimension over `ZMod 2` of
`Cl⁺(K) / Cl⁺(K)²`. -/
noncomputable def twoRank : ℕ :=
  TauCeti.twoRank (NarrowClassGroup K)

/-- The narrow class-group 2-rank is the dimension of its maximal elementary-2 quotient. -/
@[simp] theorem twoRank_def :
    twoRank K = Module.finrank (ZMod 2) (ElementaryTwoQuotient K) :=
  TauCeti.twoRank_def (NarrowClassGroup K)

/-- The maximal elementary-2 quotient of the narrow class group has `2 ^ twoRank K` elements. -/
theorem card_elementaryTwoQuotient_eq_two_pow_twoRank :
    Nat.card (ElementaryTwoQuotient K) = 2 ^ twoRank K :=
  TauCeti.card_elementaryTwoQuotient_eq_two_pow_twoRank (NarrowClassGroup K)

/-- The ordinary class-group 2-rank is at most the narrow class-group 2-rank. The inequality can
be strict for real fields because forgetting positivity is only a surjection. -/
theorem classGroupTwoRank_le_twoRank :
    ClassGroup.twoRank (𝓞 K) ≤ twoRank K := by
  rw [ClassGroup.twoRank_def, ← TauCeti.twoRank_def]
  exact TauCeti.twoRank_le_twoRank_of_surjective
    (toClassGroup (K := K)) toClassGroup_surjective

/-- **An injective forgetful map makes the narrow and ordinary class-group 2-ranks agree.** Since
forgetting positivity is always surjective, injectivity makes it an isomorphism `Cl⁺(K) ≃ Cl(K)`,
and isomorphic groups have the same 2-rank. -/
theorem twoRank_eq_classGroupTwoRank_of_injective
    (h : Function.Injective (toClassGroup (K := K))) :
    twoRank K = ClassGroup.twoRank (𝓞 K) := by
  rw [ClassGroup.twoRank_def, ← TauCeti.twoRank_def]
  exact TauCeti.twoRank_eq_of_mulEquiv
    (MulEquiv.ofBijective (toClassGroup (K := K)) ⟨h, toClassGroup_surjective⟩)

/-- **For a totally complex field, the narrow and ordinary class-group 2-ranks agree.** The
totally complex case of `twoRank_eq_classGroupTwoRank_of_injective`, where positivity is vacuous. -/
theorem twoRank_eq_classGroupTwoRank [IsTotallyComplex K] :
    twoRank K = ClassGroup.twoRank (𝓞 K) :=
  twoRank_eq_classGroupTwoRank_of_injective K toClassGroup_injective

end NumberField.NarrowClassGroup
