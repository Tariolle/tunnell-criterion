/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
public import TauCeti.NumberTheory.NumberField.Index.Discriminant
import Mathlib.GroupTheory.Perm.Cycle.Type
public import Backport.Patch.Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind


/-!
For an integral primitive element `θ` of a number field `K`, two integers measure how far the
order `ℤ[θ]` is from `𝓞 K`: the index `[𝓞 K : ℤ[θ]]` (`IntegralPrimitiveElement.index`) and the
conductor exponent `NumberField.RingOfIntegers.exponent θ`, the least positive integer `e` with
`e • 𝓞 K ⊆ ℤ[θ]`. They are different integers in general, but they have the same prime
divisors: the exponent divides the index, since the finite group `𝓞 K / ℤ[θ]` is killed by its
order, and every prime dividing the order of that group divides its exponent, by Cauchy's
theorem.

Combined with the index formula `disc (minpoly ℤ θ) = [𝓞 K : ℤ[θ]]² · disc K`, this gives the
hypothesis of the Kummer–Dedekind theorem in checkable form: a prime not dividing the
discriminant of the minimal polynomial does not divide the conductor exponent.

* `RingOfIntegers.exponent_dvd_iff`: the conductor exponent of `θ` divides `n` exactly
  when `n` lies in the conductor of `ℤ[θ]`.
* `TauCeti.NumberField.IntegralPrimitiveElement.dvd_index_iff_dvd_exponent`: a prime divides the
  index exactly when it divides the conductor exponent.
* `TauCeti.NumberField.IntegralPrimitiveElement.not_dvd_exponent_of_not_dvd_discr_minpoly`: a
  natural number not dividing `disc (minpoly ℤ θ)` does not divide the conductor exponent.
* `TauCeti.NumberField.IntegralPrimitiveElement.not_dvd_index_of_conductor_sup_span_eq_top`: an
  integer `p ≠ 1` comaximal with the conductor of `ℤ[θ]` does not divide the index.

* J. Neukirch, *Algebraic Number Theory*, Chapter I, §8.
-/

public section

open scoped NumberField
open RingOfIntegers

namespace RingOfIntegers

variable {K : Type*} [Field K]

/-- The conductor exponent of `θ` divides `n` exactly when `n` lies in the conductor of
`ℤ[θ]`. -/
theorem exponent_dvd_iff (θ : 𝓞 K) {n : ℕ} : θ.exponent ∣ n ↔ (n : 𝓞 K) ∈ conductor ℤ θ := by
  change Ideal.absNorm (Ideal.under ℤ (conductor ℤ θ)) ∣ n ↔ _
  rw [← Int.natCast_dvd_natCast, ← Int.cast_mem_ideal_iff,
    Int.cast_natCast]

end RingOfIntegers

namespace TauCeti.NumberField.IntegralPrimitiveElement

variable {K : Type*} [Field K] [NumberField K]

/-- The conductor exponent of `θ` divides the index `[𝓞 K : ℤ[θ]]`. -/
theorem exponent_dvd_index (θ : IntegralPrimitiveElement K) : θ.val.exponent ∣ θ.index := by
  rw [exponent_dvd_iff, mem_conductor_iff]
  intro b
  rw [← adjoin_def, ← nsmul_mkQ_eq_zero_iff, index_def]
  exact card_nsmul_eq_zero'

/-- A prime dividing the index `[𝓞 K : ℤ[θ]]` divides the conductor exponent of `θ`. -/
theorem dvd_exponent_of_dvd_index (θ : IntegralPrimitiveElement K) {p : ℕ} [Fact p.Prime]
    (hp : p ∣ θ.index) : p ∣ θ.val.exponent := by
  classical
  have : Fintype θ.Quotient := Fintype.ofFinite _
  rw [index_def, Nat.card_eq_fintype_card] at hp
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card p hp
  rw [← hx]
  refine (AddMonoid.addOrder_dvd_exponent x).trans ?_
  rw [AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero]
  intro g
  obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ g
  rw [nsmul_mkQ_eq_zero_iff, adjoin_def]
  exact mem_conductor_iff.mp ((exponent_dvd_iff θ.val).mp dvd_rfl) b

/-- **Index and exponent have the same prime divisors.** A prime divides the index
`[𝓞 K : ℤ[θ]]` exactly when it divides the conductor exponent of `θ`. -/
theorem dvd_index_iff_dvd_exponent (θ : IntegralPrimitiveElement K) {p : ℕ} [Fact p.Prime] :
    p ∣ θ.index ↔ p ∣ θ.val.exponent :=
  ⟨θ.dvd_exponent_of_dvd_index, fun h => h.trans θ.exponent_dvd_index⟩

end TauCeti.NumberField.IntegralPrimitiveElement
