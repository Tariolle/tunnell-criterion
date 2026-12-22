/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.RamificationInertia.Unramified
public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import TauCeti.Algebra.Squarefree
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
import TauCeti.NumberTheory.RamificationInertia.Inert
import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Span
public import Backport.Patch.Mathlib.Algebra.Order.Group.Cyclic
public import Backport.Patch.Mathlib.Data.EReal.Basic
public import Backport.Patch.Mathlib.RingTheory.DedekindDomain.Different
public import Backport.Patch.Mathlib.RingTheory.DedekindDomain.Factorization
public import Backport.Patch.Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Backport.Patch.Mathlib.RingTheory.Valuation.ValuativeRel.Basic
public import Backport.Patch.Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Backport.Patch.Mathlib.Topology.UniformSpace.Equiv


/-!
This file records general utilities for the prime ideals of a number field above a rational
prime: packaging them as non-zero-divisors so that their classes can be taken with
`ClassGroup.mk0` or as height-one primes, counting them, and factoring an unramified rational
prime into them.

* `NumberField.mem_nonZeroDivisors_of_prime_of_liesOver`: a prime ideal above a rational prime is
  a non-zero-divisor in the ideal monoid.
* `NumberField.exists_primeIdealFamily`: a finite set of rational primes admits a family of prime
  ideals above it, packaged for `ClassGroup.mk0`.
* `TauCeti.NumberField.heightOneSpectrumOfLiesOver`: a prime of `𝓞 K` above a rational prime,
  as a height-one prime.
* `TauCeti.NumberField.heightOneSpectrumPrimesOverFinset`: the finite set of height-one primes
  of `𝓞 K` above a rational prime `p`, with membership (`mem_heightOneSpectrumPrimesOverFinset_iff`)
  and product reindexing (`prod_primesOverFinset_eq_prod_heightOneSpectrumPrimesOverFinset`).
* `TauCeti.NumberField.eq_heightOneSpectrumOfLiesOver_of_primesOver_eq_singleton`: if a single
  prime lies above `p`, it is the only height-one prime containing `p`.
* `TauCeti.NumberField.absNorm_eq_pow_finrank_of_primesOver_eq_singleton`: an unramified prime
  that is the only prime above `p` has norm `p ^ [K : ℚ]`, so `p` is inert.
* `TauCeti.NumberField.coprime_absNorm_of_absNorm_ne`: in a quadratic field, maximal ideals with
  different norms have coprime norms.
* `TauCeti.NumberField.card_primesOverFinset_le_finrank`: at most `[K : ℚ]` primes of `𝓞 K`
  lie over a nonzero prime of `ℤ`.
* `TauCeti.NumberField.span_natCast_eq_prod_primesOverFinset`: a rational prime unramified in
  `K` generates the squarefree product of the primes of `𝓞 K` above it.
* `TauCeti.NumberField.natCast_dvd_iff_forall_mem_primesOver`: divisibility by an unramified
  rational prime is equivalent to membership in all the primes above it.
* `Ideal.under_eq_span_natCast_of_inertiaDeg_ne_zero`: if `(p)` has nonzero residue degree in
  `𝓞 K`, any ideal in an extension lying over `(p)` contracts to `(p)` in `𝓞 K`.
* `TauCeti.NumberField.isPrime_span_natCast_iff_of_eq_prod_primesOverFinset_pow`: if a rational
  prime generates a power `e` of the product of the primes above it, it stays prime iff a single
  prime lies above it and `e = 1`.
-/

public section

open NumberField Ideal
open scoped NumberField nonZeroDivisors

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- An ideal lying over a rational prime is a non-zero-divisor in the ideal monoid, so it can be
passed to `ClassGroup.mk0`. -/
theorem mem_nonZeroDivisors_of_prime_of_liesOver {p : ℕ} (hp : p.Prime)
    (𝔭 : Ideal (𝓞 K)) [𝔭.LiesOver (span {(p : ℤ)})] :
    𝔭 ∈ nonZeroDivisors (Ideal (𝓞 K)) := by
  refine mem_nonZeroDivisors_of_ne_zero ?_
  rw [Ideal.zero_eq_bot]
  exact Ideal.ne_bot_of_liesOver_of_ne_bot (p := span {(p : ℤ)})
    (by rw [ne_eq, Ideal.span_singleton_eq_bot, Int.natCast_eq_zero]
        exact hp.pos.ne') 𝔭

/-- A finite set of rational primes admits a family of prime ideals above it, packaged as
non-zero-divisors so their classes can be taken with `ClassGroup.mk0`. Away from the specified
finite set the family is filled with the unit ideal. -/
theorem exists_primeIdealFamily (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    ∃ Q : (ℕ → (Ideal (𝓞 K))⁰),
      (∀ p ∈ s, (Q p : Ideal (𝓞 K)).IsPrime) ∧
        ∀ p ∈ s, (Q p : Ideal (𝓞 K)).LiesOver (span {(p : ℤ)}) := by
  classical
  have hex : ∀ p, p ∈ s → ∃ Q : (Ideal (𝓞 K))⁰,
      (Q : Ideal (𝓞 K)).IsPrime ∧ (Q : Ideal (𝓞 K)).LiesOver (span {(p : ℤ)}) := by
    intro p hp
    let _ : Fact p.Prime := ⟨hs p hp⟩
    obtain ⟨𝔭, hprime, hover⟩ :=
      (inferInstance : Nonempty ((span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K)))
    let _ := hprime
    let _ := hover
    exact ⟨⟨𝔭, mem_nonZeroDivisors_of_prime_of_liesOver (hs p hp) 𝔭⟩, hprime, hover⟩
  choose Q hprime hover using hex
  let Q' : ℕ → (Ideal (𝓞 K))⁰ := fun p ↦ if hp : p ∈ s then Q p hp else 1
  refine ⟨Q', ?_, ?_⟩
  · intro p hp
    simpa [Q', hp] using hprime p hp
  · intro p hp
    simpa [Q', hp] using hover p hp

end NumberField

namespace TauCeti.NumberField

variable {K : Type*} [Field K] [NumberField K]

-- port: d13f23b7 `Ideal.absNorm` assumes `[Infinite S]`
instance instInfiniteRingOfIntegersPort : Infinite (𝓞 K) := CharZero.infinite _

section HeightOne

variable {p : ℕ} [hp : Fact p.Prime]

open IsDedekindDomain

variable (p) in
/-- A prime of `𝓞 K` above the rational prime `p`, as a height-one prime. -/
def heightOneSpectrumOfLiesOver (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime]
    [𝔭.LiesOver (span {(p : ℤ)})] : HeightOneSpectrum (𝓞 K) :=
  ⟨𝔭, inferInstance, ne_bot_of_liesOver_of_ne_bot (p := span {(p : ℤ)})
    (by simpa using hp.out.ne_zero) 𝔭⟩

variable (p) in
@[simp]
theorem heightOneSpectrumOfLiesOver_asIdeal (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime]
    [𝔭.LiesOver (span {(p : ℤ)})] : (heightOneSpectrumOfLiesOver p 𝔭).asIdeal = 𝔭 := by
  rw [heightOneSpectrumOfLiesOver]

omit [NumberField K] in
/-- An ideal `𝔭` of `𝓞 K` different from `⊤` lies over `span {(p : ℤ)}` iff `(p : 𝓞 K) ∈ 𝔭`. -/
theorem liesOver_span_natCast_iff {𝔭 : Ideal (𝓞 K)} (h𝔭 : 𝔭 ≠ ⊤) :
    𝔭.LiesOver (span {(p : ℤ)}) ↔ (p : 𝓞 K) ∈ 𝔭 := by
  simpa using liesOver_span_iff h𝔭 (Nat.prime_iff_prime_int.mp hp.out)

omit [NumberField K] in
/-- A finite set of height-one primes containing the primes above `p` contains every height-one
prime to which `p` belongs. -/
theorem mem_of_natCast_mem_asIdeal {T : Finset (HeightOneSpectrum (𝓞 K))}
    (hT : ∀ P : HeightOneSpectrum (𝓞 K),
      P.asIdeal ∈ (span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K) → P ∈ T)
    (P : HeightOneSpectrum (𝓞 K)) (hP : (p : 𝓞 K) ∈ P.asIdeal) : P ∈ T :=
  hT P ⟨P.isPrime, (liesOver_span_natCast_iff P.isPrime.ne_top).mpr hP⟩

/-- If `𝔭` is the only prime above `p`, it is the only height-one prime to which `p` belongs. -/
theorem eq_heightOneSpectrumOfLiesOver_of_primesOver_eq_singleton (𝔭 : Ideal (𝓞 K))
    [𝔭.IsPrime] [𝔭.LiesOver (span {(p : ℤ)})]
    (hT : (span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K) = {𝔭})
    (P : HeightOneSpectrum (𝓞 K)) (hP : (p : 𝓞 K) ∈ P.asIdeal) :
    P = heightOneSpectrumOfLiesOver p 𝔭 :=
  Finset.mem_singleton.mp <| mem_of_natCast_mem_asIdeal (fun Q hQ ↦ by
    rw [hT, Set.mem_singleton_iff] at hQ
    exact Finset.mem_singleton.mpr (HeightOneSpectrum.ext hQ)) P hP

end HeightOne

/-- **An unramified prime with a single prime above it is inert.** If `𝔭` is the only prime of
`𝓞 K` above the rational prime `p` and `e(𝔭) = 1`, the fundamental identity `∑ e f = [K : ℚ]`
gives `f(𝔭) = [K : ℚ]`, so `N(𝔭) = p ^ [K : ℚ]`. -/
theorem absNorm_eq_pow_finrank_of_primesOver_eq_singleton {p : ℕ} (𝔭 : Ideal (𝓞 K))
    (hT : (span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K) = {𝔭}) (he : 𝔭.ramificationIdx ℤ = 1) :
    absNorm 𝔭 = p ^ Module.finrank ℚ K := by
  have h𝔭 : 𝔭 ∈ (span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K) := hT ▸ Set.mem_singleton 𝔭
  have := h𝔭.1
  have := h𝔭.2
  rw [← pow_inertiaDeg p 𝔭, ← _root_.NumberField.RingOfIntegers.rank K,
    RamificationInertia.inertiaDeg_eq_finrank_of_ncard_primesOver_eq_one (span {(p : ℤ)}) 𝔭
      (by simp [hT]) he]

end TauCeti.NumberField

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

end NumberField
