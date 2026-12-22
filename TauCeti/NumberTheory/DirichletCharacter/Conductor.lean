/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Data.Nat.GCD.BigOperators
import TauCeti.Algebra.GroupWithZero.Divisibility
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.GCD.Basic
import TauCeti.NumberTheory.DirichletCharacter.Basic
public import Backport.Patch.Mathlib.NumberTheory.DirichletCharacter.Basic


/-!
Inversion preserves primitivity, and a primitive character is trivial exactly at level one;
accordingly `χ.primitiveCharacter = 1 ↔ χ = 1`, while `χ.primitiveCharacter` vanishes at every
prime dividing `χ.conductor`. Writing `n = p ^ k * m` with `p` prime and `¬ p ∣ m`, a character
modulo `n` factors through `m` iff `p` does not divide its conductor; at prime-power level `p ^ k`,
`p ∣ χ.conductor ↔ χ ≠ 1`, so every nonprincipal character of prime level is primitive.

An injective change of coefficient ring preserves factorization through a lower level, hence the
conductor and primitivity of a Dirichlet character. The conductor of a product of Dirichlet
characters with pairwise coprime conductors is the product of their conductors. A character can be
cancelled by multiplying by a character of a prescribed level exactly when its conductor divides
that level. If twisting `χ` by `ψ` makes it factor through a level `m` coprime to the conductor of
`ψ`, the conductor of `χ` splits as its part dividing `m` times the conductor of `ψ`.

* `DirichletCharacter.instNeZeroConductor`: `NeZero χ.conductor` when `[NeZero n]`.
* `DirichletCharacter.IsPrimitive.eq_one_iff`, `DirichletCharacter.primitiveCharacter_eq_one_iff`:
  a primitive character at nonzero level is principal iff the level is `1`, and
  `χ.primitiveCharacter = 1 ↔ χ = 1`.
* `DirichletCharacter.three_le_conductor_of_ne_one`, `DirichletCharacter.conductor_le_level`: a
  nonprincipal character at a nonzero level has conductor at least `3`, and the conductor is at
  most a nonzero level.
* `DirichletCharacter.primitiveCharacter_apply_prime_eq_zero`: `χ.primitiveCharacter p = 0` when
  `p` is prime and `p ∣ χ.conductor`.
* `DirichletCharacter.natCast_eq_ite_coprime_primitiveCharacter`: `χ m = χ.primitiveCharacter m`
  for `m` prime to `n / χ.conductor`, and `χ m = 0` otherwise.
* `DirichletCharacter.factorsThrough_iff_not_dvd_conductor`: for `n = p ^ k * m` with `p` prime and
  `¬ p ∣ m`, `χ.FactorsThrough m ↔ ¬ p ∣ χ.conductor`.
* `DirichletCharacter.dvd_conductor_iff_ne_one_of_prime_pow`: for `χ` modulo `p ^ k`,
  `p ∣ χ.conductor ↔ χ ≠ 1`.
* `DirichletCharacter.isPrimitive_of_ne_one_of_prime`: every nonprincipal character modulo a prime
  `p` is primitive.
* `DirichletCharacter.conductor_ringHomComp`, `DirichletCharacter.isPrimitive_ringHomComp_iff`:
  injective ring homomorphisms preserve conductor and primitivity.
* `DirichletCharacter.conductor_mul_of_coprime`,
  `DirichletCharacter.conductor_prod_of_pairwise_coprime`: multiplicativity of conductors across
  coprime products.
* `DirichletCharacter.exists_mul_eq_one_iff_conductor_dvd`: a character can be cancelled at a
  prescribed level iff its conductor divides that level.
* `DirichletCharacter.conductor_eq_gcd_mul_of_mul_factorsThrough`: if `χ * ψ` factors through a
  level `m` coprime to `ψ.conductor`, then `χ.conductor = χ.conductor.gcd m * ψ.conductor`.
* `DirichletCharacter.conductor_mul_eq_mul_of_coprime`,
  `DirichletCharacter.IsPrimitive.mul_of_coprime`: the same conductor law for the common-level
  product, and primitivity of that product for primitive characters of coprime levels.

For the latter fact in quadratic twisting, see Davenport, *Multiplicative Number Theory*,
3rd ed., Chapter 9, and `New.isPrimitive_quadTwist` in `grh-lean`, `Lib/Analytic/QuadraticTwist`
(revision `72fead1`).
-/

public section

namespace DirichletCharacter

/-- A primitive character is principal exactly when its level is one. -/
theorem IsPrimitive.eq_one_iff {R : Type*} [CommMonoidWithZero R] {n : ℕ} [NeZero n]
    {χ : DirichletCharacter R n} (hχ : χ.IsPrimitive) : χ = 1 ↔ n = 1 := by
  rw [eq_one_iff_conductor_eq_one, (isPrimitive_def _).mp hχ]

/-! ### Injective changes of the coefficient ring -/

/-! ### Products with coprime conductors -/

/-- The conductor of a product of two Dirichlet characters with coprime conductors is the product
of their conductors. -/
theorem conductor_mul_of_coprime {R : Type*} [CommMonoidWithZero R] {N : ℕ}
    {χ ψ : DirichletCharacter R N} (hcop : χ.conductor.Coprime ψ.conductor) :
    (χ * ψ).conductor = χ.conductor * ψ.conductor := by
  -- Each factor's conductor divides that of the product, since `χ = (χ * ψ) * ψ⁻¹`.
  have key {χ ψ : DirichletCharacter R N} (h : χ.conductor.Coprime ψ.conductor) :
      χ.conductor ∣ (χ * ψ).conductor := by
    refine h.dvd_of_dvd_mul_right ?_
    simpa only [mul_inv_cancel_right, conductor_inv] using
      (conductor_mul_dvd_lcm_conductor (χ * ψ) ψ⁻¹).trans (Nat.lcm_dvd_mul _ _)
  refine Nat.dvd_antisymm ((conductor_mul_dvd_lcm_conductor χ ψ).trans (Nat.lcm_dvd_mul _ _)) ?_
  exact hcop.mul_dvd_of_dvd_of_dvd (key hcop) (mul_comm ψ χ ▸ key hcop.symm)

/-- The conductor of a finite product of Dirichlet characters with pairwise coprime conductors is
the product of their conductors, provided the index set is nonempty or the level is nonzero. -/
theorem conductor_prod_of_pairwise_coprime {R ι : Type*} [CommMonoidWithZero R]
    {N : ℕ} {s : Finset ι} {χ : ι → DirichletCharacter R N}
    (hcop : (s : Set ι).Pairwise fun i j ↦ (χ i).conductor.Coprime (χ j).conductor)
    (hlevel : s.Nonempty ∨ N ≠ 0) :
    (∏ i ∈ s, χ i).conductor = ∏ i ∈ s, (χ i).conductor := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : NeZero N := ⟨hlevel.resolve_left (by simp)⟩
    simp [conductor_one]
  | @insert i s hi ih =>
    rcases s.eq_empty_or_nonempty with rfl | hsne
    · simp
    have ih := ih (hcop.mono (by simp)) (Or.inl hsne)
    have hc : (χ i).conductor.Coprime (∏ j ∈ s, (χ j).conductor) :=
      Nat.Coprime.prod_right fun j hj ↦ hcop (by simp) (by simp [hj])
        (ne_of_mem_of_not_mem hj hi).symm
    rw [Finset.prod_insert hi, conductor_mul_of_coprime (ih ▸ hc), ih, Finset.prod_insert hi]

end DirichletCharacter
