/-
Copyright (c) 2026 Xavier Généreux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Généreux, María Inés de Frutos Fernández, Miriam Philipp, Justus Springer, Junyan Xu

Backported from Mathlib 31ce06eaadf4a200c0e1407c5f10953cf606b8f8 (used by TauCeti 0ebf08ec).
-/
module

public import Mathlib.RingTheory.Algebraic.Basic
public import Backport.Patch.Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Backport.Patch.Mathlib.Algebra.Ring.GeomSum
public import Backport.Patch.Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Pi
public import Backport.Patch.Mathlib.RingTheory.Ideal.Maps
public import Backport.Patch.Mathlib.RingTheory.Localization.FractionRing
public import Backport.Patch.Mathlib.SetTheory.Cardinal.Finite
public import Backport.Patch.Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Polynomials and adjoining transcendental elements

This file establishes some basic properties about `R[s]` when `s` is transcendental over `R`.
These are mostly just carried over from the polynomial ring `R[X]`.

## Main definitions:
* `Polynomial.algEquivOfTranscendental`: Given a transcendental element `s : S` over `R`, the
  `R`-algebra equivalence between `R[X]` and `R[s]` given by sending `X` to `s`.
* `Algebra.adjoin.evalOfTranscendental`: If `s : S` is transcendental over `R`,
  we get an `R`-algebra homomorphism given by evaluation at some element `c`.

## Main results
* `Transcendental.euclideanDomainAdjoin`: Given a transcendental element `s : S` over `F`, `F[s]`
  is a euclidean domain.
* `Transcendental.uniqueFactorizationMonoid_adjoin`: Given a transcendental element `s : S` over
  `R`, a unique factorization monoid, `R[s]` is a unique factorization monoid as well.
-/

public noncomputable section

variable {R S : Type*}

open Algebra

variable [CommRing R] [Ring S] [Algebra R S]

variable (s : S)

namespace Polynomial







end Polynomial

namespace Algebra

open Ideal Polynomial

variable {T : Type*} [CommRing T] [Algebra R T] {p : R[X]}

/-- If `s : S` is transcendental over `R`, we get an `R`-algebra homomorphism given by
evaluation at some element `c`.

For the more general case where `s` is not nec. transcendental see `Algebra.adjoin.liftSingleton`.
-/
def adjoin.evalOfTranscendental (ht : Transcendental R s) (c : T) : R[s] →ₐ[R] T :=
  (aeval c).comp (algEquivOfTranscendental R s ht).symm

@[simp]
theorem adjoin.evalOfTranscendental_aeval (ht : Transcendental R s) (c : T) :
    evalOfTranscendental s ht c (p.aeval (s : R[s])) = p.aeval c := by
  simp_all [evalOfTranscendental]

theorem adjoin.evalOfTranscendental_eq_zero_iff (ht : Transcendental R s) (x : R[s]) (c : R) :
    evalOfTranscendental s ht c x = 0 ↔ ((s : R[s]) - algebraMap R R[s] c) ∣ x := by
  simp [evalOfTranscendental, ← map_dvd_iff (algEquivOfTranscendental R s ht).symm,
    Polynomial.dvd_iff_isRoot]

end Algebra

/-! ### Instances
We can not directly get the instances on `R[s]` from `(h : Transcendental R s)` because
it is an explicit argument.

Since this can be cumbersome in a file where these instances are often needed,
we also provide `Fact` versions that are instances.
-/
section instances

open Polynomial

variable {s}

/-- Given a transcendental element `s : S` over `F`, `F[s]` is a euclidean domain. -/
abbrev Transcendental.euclideanDomainAdjoin {F : Type*} [Field F] [Algebra F S]
    (h : Transcendental F s) : EuclideanDomain F[s] :=
  (algEquivOfTranscendental F s h).symm.euclideanDomain

instance {F : Type*} [Field F] [Algebra F S] [h : Fact (Transcendental F s)] :
    EuclideanDomain F[s] :=
  h.out.euclideanDomainAdjoin

variable [UniqueFactorizationMonoid R]


instance [h : Fact (Transcendental R s)] : UniqueFactorizationMonoid R[s] :=
  h.out.uniqueFactorizationMonoid_adjoin

theorem Transcendental.wfDvdMonoid_adjoin (ht : Transcendental R s) : WfDvdMonoid R[s] :=
  have := ht.uniqueFactorizationMonoid_adjoin
  inferInstance

end instances

end
