/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import Mathlib.RingTheory.Valuation.ValuativeRel.Basic
public import Mathlib.Algebra.Field.Subfield.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import Mathlib.RingTheory.Valuation.ValuationRing
import TauCeti.Algebra.GroupWithZero.Range
public import Backport.Patch.Mathlib.Algebra.Order.Group.Cyclic
public import Backport.Patch.Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Endomorphism
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.RingTheory.FractionalIdeal.Basic
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Backport.Patch.Mathlib.RingTheory.Localization.NumDen
public import Backport.Patch.Mathlib.RingTheory.Valuation.ValuativeRel.Basic
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
Let `R` be a discrete valuation ring with fraction field `K`, and let `v` be the valuation on `K`
attached to the maximal ideal of `R` (`IsDiscreteValuationRing.maximalIdeal`). Mathlib's
`IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem` reads `v r < 1`, for `r : R`, as
membership in the ideal underlying that height-one prime. This file restates it with the local
ring's maximal ideal, and with divisibility by a uniformiser. On `R` itself, the `𝔪`-adic
valuation `intValuation` compares elements by divisibility and vanishes only at `0`.

It also compares the valuation of a discrete valuation ring `S` with that of a valued field `K`
whose valuation ring maps to `S` through a local homomorphism: the valuation of `S`, restricted
along `K → Frac(S)`, is equivalent to the valuation of `K`.

Finally, the valuation ring of a surjective valuation from a field into a linearly ordered
commutative group with zero is a discrete valuation ring once the units of the target form a
nontrivial cyclic group, as for a normalized `ℤᵐ⁰`-valuation.

* `TauCeti.IsDiscreteValuationRing.valuation_algebraMap_lt_one_iff_mem`: `v r < 1` exactly when
  `r` lies in the maximal ideal.
* `TauCeti.IsDiscreteValuationRing.intValuation_le_intValuation_iff_dvd`: on `R`, the `𝔪`-adic
  valuation satisfies `v x ≤ v y` exactly when `y ∣ x`.
* `IsDedekindDomain.HeightOneSpectrum.supp_intValuation`: the adic valuation of a height-one
  prime of a Dedekind domain has zero support.
* `Irreducible.valuation_algebraMap_lt_one_iff_dvd` and
  `Irreducible.valuation_algebraMap_eq_one_iff_not_dvd`: for a uniformiser `ϖ`, `v r < 1` exactly
  when `ϖ ∣ r`, and `v r = 1` exactly when `ϖ ∤ r`.
* `TauCeti.isEquiv_comap_valuation_maximalIdeal_of_isLocalHom`: a discrete valuation ring
  dominating the valuation ring of `K` restricts to the valuation class of `K`.
* `Valuation.valuationSubring_isDiscreteValuationRing_of_surjective`: for a surjective valuation
  from a field into a linearly ordered commutative group with zero `Γ₀` with `Γ₀ˣ` nontrivial and
  cyclic, the valuation ring is a discrete valuation ring.
-/

public section

open IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

namespace TauCeti.IsDiscreteValuationRing

/-- An element of a discrete valuation ring has valuation less than one in the fraction field
exactly when it lies in the maximal ideal. -/
theorem valuation_algebraMap_lt_one_iff_mem (r : R) :
    valuation K (_root_.IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K r) < 1 ↔
      r ∈ IsLocalRing.maximalIdeal R :=
  -- `(maximalIdeal R).asIdeal` is by definition `IsLocalRing.maximalIdeal R`
  valuation_lt_one_iff_mem _ r

end TauCeti.IsDiscreteValuationRing

namespace IsDedekindDomain.HeightOneSpectrum

end IsDedekindDomain.HeightOneSpectrum

namespace Irreducible

variable {K} {ϖ : R}

/-- An element of a discrete valuation ring has valuation less than one in the fraction field
exactly when the uniformiser divides it. -/
theorem valuation_algebraMap_lt_one_iff_dvd (hϖ : Irreducible ϖ) (r : R) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K r) < 1 ↔ ϖ ∣ r := by
  rw [TauCeti.IsDiscreteValuationRing.valuation_algebraMap_lt_one_iff_mem, hϖ.maximalIdeal_eq,
    Ideal.mem_span_singleton]

end Irreducible

namespace TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] {M : Type*} [Field M] [Algebra K M]
  {S : Type*} [CommRing S] [IsDomain S] [_root_.IsDiscreteValuationRing S] [Algebra S M]
  [IsFractionRing S M] [Algebra (ValuativeRel.valuation K).integer S]
  [IsLocalHom (algebraMap (ValuativeRel.valuation K).integer S)]

end TauCeti

namespace Valuation

variable {K : Type*} [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

/-- The valuation ring of a surjective valuation is a discrete valuation ring once `Γ₀ˣ` is
nontrivial and cyclic. -/
theorem valuationSubring_isDiscreteValuationRing_of_surjective [IsCyclic Γ₀ˣ] [Nontrivial Γ₀ˣ]
    (v : Valuation K Γ₀) (hv : Function.Surjective v) :
    _root_.IsDiscreteValuationRing v.valuationSubring :=
  have : Nontrivial (MonoidWithZeroHom.ofClass v).valueGroup :=
    (MonoidWithZeroHom.ofClass v).nontrivial_valueGroup_of_surjective hv
  valuationSubring_isDiscreteValuationRing v

end Valuation
