/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Int
public import TauCeti.NumberTheory.RamificationInertia.Galois
public import TauCeti.NumberTheory.RamificationInertia.Splitting
public import Backport.Patch.Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Backport.Patch.Mathlib.RingTheory.Trace.Basic


/-!
For a finite Galois number field `K / ℚ`, a rational prime `p` splits completely — meaning
there are exactly `[K : ℚ]` primes of `𝓞 K` above `p` — if and only if `p` is unramified with
residue degree one, i.e. both the ramification index `e` and the inertia degree `f` (which are
common to all primes above `p`, the extension being Galois) equal `1`.

One direction needs no Galois hypothesis at all: a full complement of primes already forces
`e = f = 1` at each of them, directly from the fundamental identity, and hence identifies each
residue field with the prime field.

The relative criteria apply to a finite Galois extension `L / K` and a base ring over which
`Gal(L/K)` acts as a Galois group on `𝓞 L`. They include the rings of integers `𝓞 K` and,
when `K = ℚ`, the rational integers. This is the count form of the fundamental identity
`(#primes) · e · f = [L : K]`: the number of primes is maximal exactly when `e = f = 1`.
Equivalently, the decomposition group of a prime above the base ideal is trivial. These
criteria connect complete splitting with the residue conditions used in prime-splitting laws.

* `NumberField.ncard_primesOver_eq_finrank_iff_of_isGalois`: the relative criterion over an
  arbitrary Dedekind base.
* `NumberField.ncard_primesOver_eq_finrank_iff`: the rational-prime specialization.
* `Ideal.isUnramifiedAt_of_ncard_primesOver_eq_finrank`: complete splitting implies
  unramifiedness in any extension of number fields.
* `Ideal.bijective_algebraMap_int_quotient_of_ncard_primesOver_eq_finrank`:
  complete splitting makes each residue field the prime field.
* `Ideal.absNorm_eq_of_ncard_primesOver_eq_finrank`: a prime above a completely split
  rational prime has that prime as its absolute norm.
* `TauCeti.exists_isPrime_and_absNorm_eq_of_ncard_primesOver_eq_finrank`: existence of such
  a prime ideal.
* `NumberField.ncard_primesOver_eq_finrank_iff_stabilizer_eq_bot`: the relative
  orbit–stabilizer form of the splitting criterion.
* `NumberField.ncard_primesOver_ringOfIntegers_rat`: every rational prime splits completely in
  `ℚ`.

Two of Mathlib's fundamental identities are used, according to whether a Galois hypothesis is
available. The splitting criterion itself rests on the Galois identity
(`Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn`). The consequences drawn without
a Galois hypothesis — that complete splitting forces `e = f = 1`, and hence that the residue field
at `Q` is the prime field — rest instead on the general identity for finite flat extensions of
domains (`Ideal.sum_ramification_inertia_eq_finrank`), applied through
the general theorem in `TauCeti.NumberTheory.RamificationInertia.Splitting`.
The decomposition-group criterion uses the description of the primes above an ideal as one
orbit (`Algebra.IsInvariant.orbit_eq_primesOver`) and orbit–stabilizer
(`MulAction.index_stabilizer`), through `TauCeti.NumberTheory.RamificationInertia.Galois`.
-/

public section

open NumberField Ideal Module MulAction
open scoped Pointwise

namespace NumberField

variable (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  [IsGalois K L]

end NumberField

namespace Ideal

/-- **The absolute norm of a prime above a completely split rational prime is that prime.** If
`p` splits completely in `K` then the inertia degree at each prime `𝔭` above `p` is `1`, so the
residue field at `𝔭` is `ℤ/p` and `N(𝔭) = p`. No Galois hypothesis is needed. -/
theorem absNorm_eq_of_ncard_primesOver_eq_finrank {K : Type*} [Field K] [NumberField K]
    {p : ℕ} (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] [𝔭.LiesOver (span {(p : ℤ)})]
    (hsplit : (primesOver (span {(p : ℤ)}) (𝓞 K)).ncard = finrank ℚ K) :
    absNorm 𝔭 = p := by
  have hinertia : 𝔭.inertiaDeg ℤ = 1 :=
    (ramificationIdx_eq_one_and_inertiaDeg_eq_one_of_ncard_primesOver_eq_finrank
      (span {(p : ℤ)}) 𝔭 (by rwa [NumberField.RingOfIntegers.rank])).2
  rw [← Ideal.pow_inertiaDeg p 𝔭, hinertia, pow_one]

end Ideal

namespace TauCeti

/-- If `p` splits completely in a number field `K`, some prime ideal of `𝓞 K` above `(p)`
has absolute norm `p`. -/
theorem exists_isPrime_and_absNorm_eq_of_ncard_primesOver_eq_finrank
    {K : Type*} [Field K] [NumberField K] {p : ℕ}
    (hsplit : (primesOver (span {(p : ℤ)}) (𝓞 K)).ncard = finrank ℚ K) :
    ∃ I : Ideal (𝓞 K), I.IsPrime ∧ I.LiesOver (span {(p : ℤ)}) ∧ absNorm I = p := by
  obtain ⟨I, hI, hover⟩ := Set.nonempty_of_ncard_ne_zero (hsplit.trans_ne finrank_pos.ne')
  have := hI
  have := hover
  exact ⟨I, hI, hover, absNorm_eq_of_ncard_primesOver_eq_finrank I hsplit⟩

end TauCeti
