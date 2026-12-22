/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- Proof-only: Krull–Akizuki supplies the Noetherian half, and is not named in any statement.

import TauCeti.RingTheory.IntegralClosure.NormalizationFinite
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Localization.Integral
public import Backport.Patch.Mathlib.CategoryTheory.Linear.Basic
public import Backport.Patch.Mathlib.GroupTheory.Subgroup.Simple
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Backport.Patch.Mathlib.RingTheory.Localization.NumDen
public import Backport.Patch.Mathlib.RingTheory.Valuation.Basic
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
Let `A` be a Noetherian domain of dimension at most one with fraction field `K`, and let `L` be a
finite extension of `K`. Any integral closure of `A` in `L` is a Dedekind domain. Neither integral
closedness of `A` nor separability of `L / K` is required. In particular, this applies to the
normalization of a singular affine curve and to inseparable function-field extensions.

* `TauCeti.IsIntegralClosure.isDedekindDomain`: the result for any ring `C` known to be an integral
  closure of `A` in `L`.
* `TauCeti.integralClosure.isDedekindDomain`: the result for Mathlib's `integralClosure A L`, with
  a fraction field chosen by the caller.
* `TauCeti.integralClosure.isDedekindDomain_fractionRing`: the instance with `K := FractionRing A`.
* `TauCeti.IsIntegralClosure.flat`: over a Dedekind base `A`, an integral closure of `A` in a
  torsion-free `A`-algebra is a flat `A`-module.

The abstract form applies, for example, to a subring of a function field known to be an integral
closure. The ring `C` need not be assumed to be a domain: its map into the field `L` is injective.

Krull–Akizuki gives Noetherianity without separability, but does not assert that the integral
closure is a finite `A`-module. That stronger conclusion requires additional hypotheses on the
base ring or extension. For example, Mathlib proves module finiteness for separable extensions
when `A` is integrally closed, and `TauCeti.IsIntegralClosure.finite_adjoin`
proves it over a polynomial subalgebra of a function field without separability.

The proof follows Mathlib's `IsIntegralClosure.isDedekindDomain`
(`Mathlib/RingTheory/DedekindDomain/IntegralClosure.lean`), replacing its separable Noetherianity
argument with Krull–Akizuki, `TauCeti.IsIntegralClosure.isNoetherianRing`.
-/

public section

namespace TauCeti

/-- An integral closure of a Noetherian domain of dimension at most one in a finite extension
of its fraction field is a Dedekind domain. Neither integral closedness of the base ring nor
separability of the extension is required. The integral closure need not be assumed to be a domain.

This does not assert finiteness as a module over the base ring. -/
theorem IsIntegralClosure.isDedekindDomain (A : Type*) [CommRing A]
    [IsNoetherianRing A] [Ring.DimensionLEOne A]
    (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K] (L : Type*) [Field L] [Algebra A L]
    [Algebra K L] [IsScalarTower A K L] [Module.Finite K L] (C : Type*) [CommRing C]
    [Algebra A C] [Algebra C L] [IsScalarTower A C L] [IsIntegralClosure C A L] :
    IsDedekindDomain C :=
  have : IsDomain A := Function.Injective.isDomain (algebraMap A K)
    (IsFractionRing.injective A K)
  have : IsDomain C := Function.Injective.isDomain (algebraMap C L)
    (IsIntegralClosure.algebraMap_injective C A L)
  have : IsFractionRing C L := IsIntegralClosure.isFractionRing_of_finite_extension A K L C
  have : Algebra.IsIntegral A C := IsIntegralClosure.isIntegral_algebra A L
  { _root_.TauCeti.IsIntegralClosure.isNoetherianRing (A := A) (L := L) K C,
    Ring.DimensionLEOne.of_isIntegral A C,
    (isIntegrallyClosed_iff L).mpr fun {x} hx =>
      ⟨IsIntegralClosure.mk' C x (isIntegral_trans (R := A) _ hx),
        IsIntegralClosure.algebraMap_mk' _ _ _⟩ with : IsDedekindDomain C }

/-- The integral closure of a Noetherian domain of dimension at most one in a finite extension
of its fraction field is a Dedekind domain, with no separability hypothesis.

This cannot be an instance since `K` cannot be inferred; see
`integralClosure.isDedekindDomain_fractionRing` for the instance with `K := FractionRing A`. -/
theorem integralClosure.isDedekindDomain (A : Type*) [CommRing A] [IsNoetherianRing A]
    [Ring.DimensionLEOne A]
    (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K] (L : Type*) [Field L] [Algebra A L]
    [Algebra K L] [IsScalarTower A K L] [Module.Finite K L] :
    IsDedekindDomain (integralClosure A L) :=
  IsIntegralClosure.isDedekindDomain A K L (integralClosure A L)

end TauCeti
