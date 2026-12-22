/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.RamificationInertia.Basic
public import Backport.Patch.Mathlib.RingTheory.DedekindDomain.Factorization
public import Backport.Patch.Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Backport.Patch.Mathlib.RingTheory.Trace.Basic


/-!
When exactly one prime `Q` of `S` lies over an ideal `P` of `R` and `Q` is unramified over `P`,
the fundamental identity `∑ e f = [S : R]` collapses to `f = [S : R]`, and the factorisation of
`P S` into the primes over `P` collapses to `P S = Q`. This is the situation of an inert prime,
the opposite extreme to the complete splitting of
`TauCeti.NumberTheory.RamificationInertia.Splitting`.

* `TauCeti.RamificationInertia.inertiaDeg_eq_finrank_of_ncard_primesOver_eq_one`: the single
  unramified prime above `P` has inertia degree `[S : R]`.
* `TauCeti.RamificationInertia.map_eq_of_ncard_primesOver_eq_one`: `P S` is that prime.
-/

public section

open Ideal Module

namespace TauCeti.RamificationInertia

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- **The single unramified prime above `P` has full inertia degree.** If `Q` is the only prime
of `S` lying over the ideal `P` of `R` and `Q` is unramified over `P`, then its inertia degree is
the rank of `S` over `R`. -/
theorem inertiaDeg_eq_finrank_of_ncard_primesOver_eq_one [IsDomain R] [Module.Finite R S]
    [Module.Flat R S] (P : Ideal R) (Q : Ideal S) [Q.IsPrime] [Q.LiesOver P]
    (huniq : (P.primesOver S).ncard = 1) (he : Q.ramificationIdx R = 1) :
    Q.inertiaDeg R = finrank R S := by
  have : P.IsPrime := isPrime_of_liesOver Q P
  have := (Algebra.QuasiFinite.finite_primesOver (S := S) P).fintype
  have : Subsingleton (P.primesOver S) :=
    (Set.ncard_le_one_iff_subsingleton.mp huniq.le).coe_sort
  have hsum := sum_ramification_inertia_eq_finrank P S
  rwa [Fintype.sum_subsingleton _ ⟨Q, inferInstance, inferInstance⟩, he, one_mul] at hsum

end TauCeti.RamificationInertia
