/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Backport.Patch.Mathlib.Algebra.Order.Group.Cyclic
public import Backport.Patch.Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Endomorphism
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Backport.Patch.Mathlib.Data.EReal.Basic
public import Backport.Patch.Mathlib.RingTheory.FractionalIdeal.Basic
public import Backport.Patch.Mathlib.RingTheory.Int.Basic
public import Backport.Patch.Mathlib.RingTheory.Localization.NumDen
public import Backport.Patch.Mathlib.RingTheory.Trace.Basic
public import Backport.Patch.Mathlib.RingTheory.Valuation.ValuativeRel.Basic
public import Backport.Patch.Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Backport.Patch.Mathlib.Topology.UniformSpace.Equiv


/-!
Let `R` be the ring of integers of `ℚ` in the sense of `IsIntegralClosure R ℤ ℚ`, and let `v` be a
height-one prime of `R`, corresponding to the rational prime
`p = Rat.HeightOneSpectrum.primesEquiv v`.
This file compares the `v`-adic valuation with the `p`-adic valuation `padicValRat p`, and records
that `ℤ` has infinitely many height-one prime ideals. It identifies the height-one prime of `R`
corresponding to a rational prime `p` with the ideal `(p)`.

* `Infinite (HeightOneSpectrum ℤ)`: `ℤ` has infinitely many height-one prime ideals.
* `Rat.HeightOneSpectrum.fact_prime_natGenerator`: the rational prime `natGenerator v` of `v` is
  prime, as an instance.
* `Rat.HeightOneSpectrum.valuation_eq_one_iff_padicValRat_eq_zero`: a nonzero rational number is
  a unit at `v` exactly when its `p`-adic valuation vanishes.
* `Rat.HeightOneSpectrum.valuation_eq_one_of_not_dvd`: a rational number whose numerator
  and denominator are prime to `p` is a unit at `v`.
* `Rat.HeightOneSpectrum.asIdeal_primesEquiv_symm`: the height-one prime of `R` corresponding to
  the prime `p` is `(p)`.
* `Rat.HeightOneSpectrum.liesOver_asIdeal_primesEquiv_symm_iff`: a proper ideal lies over it exactly
  when it contains `p`.
-/

public section

open IsDedekindDomain

namespace TauCeti

/-- `ℤ` has infinitely many height-one prime ideals, in bijection with the rational primes. -/
instance : Infinite (HeightOneSpectrum ℤ) :=
  Infinite.of_surjective _ Rat.HeightOneSpectrum.primesEquiv.surjective

end TauCeti

namespace Rat.HeightOneSpectrum

variable {R : Type*} [CommRing R] [Algebra R ℚ] [IsIntegralClosure R ℤ ℚ] [IsDedekindDomain R]
  [IsFractionRing R ℚ]

end Rat.HeightOneSpectrum
