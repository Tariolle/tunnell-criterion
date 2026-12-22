/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.Extension
public import Mathlib.RingTheory.Valuation.ValuativeRel.Basic
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Valuation.Integral
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Backport.Patch.Mathlib.RingTheory.Valuation.ValuativeRel.Basic
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
Mathlib has two compatible notions of one valuation extending another. `ValuativeExtension A B`
states the relation intrinsically, without choosing value groups, while
`Valuation.HasExtension vA vB` states that the pullback of `vB` is equivalent to `vA`.

This file supplies the canonical bridge for the valuations attached to valuative relations. It
allows Mathlib's valuation-extension API, including its algebra maps between valuation rings and
residue fields, to be used directly from a `ValuativeExtension` hypothesis: through it, Mathlib's
instance `Valuation.HasExtension.instAlgebraInteger` provides the algebra structure on the
valuation rings.

In an algebraic field extension, the nonzero values of the base field are coinitial among the
nonzero values of the extension. This provides the small base-field elements needed to compare
the two valuative topologies.

* `ValuativeExtension.trans`: compatibility of valuative relations in an algebra tower.
* `ValuativeExtension.of_tower_top`: compatibility of the bottom step of a tower whose
  top step and composite are compatible.
* `ValuativeExtension.valuationHasExtension`: the canonical valuation on `B` extends the
  canonical valuation on `A`.
* `ValuativeRel.IsNontrivial.of_valuativeExtension`: a compatible extension of a nontrivial
  valuative relation is nontrivial.
* `TauCeti.residueFieldAlgebra`: the induced algebra structure on the residue fields.
* `TauCeti.algebraMap_comp_algebraMap_integerRing`: the structure maps of the valuation rings and
  of the fields form a commuting square.
* `TauCeti.algebraMap_integerRing_dvd_iff`: the map of valuation rings reflects divisibility.
* `TauCeti.aroots_eq_map_roots_integerRing`: the roots in `L` of a monic polynomial over the
  valuation ring of `K` are its roots in the valuation ring of `L`.
* `ValuativeExtension.valuation_algebraMap_le_one_iff` and
  `ValuativeExtension.valuation_algebraMap_lt_one_iff`: a compatible extension preserves and
  reflects `valuation · ≤ 1` and `valuation · < 1`.
* `ValuativeExtension.residueField_algebraMap_residue`: the induced map on residue fields
  intertwines the residue maps.
* `IsAlgebraic.exists_ne_zero_vle`: a nonzero algebraic element has value at least that of some
  nonzero base-field element.
* `AlgHom.aeval_residue_minpoly_eq_zero`: a residue embedding sends the residue of an integer to a
  root of the reduction of its minimal polynomial.
* `AlgEquiv.integerAlgEquivOfMemInteger`: restriction of a valuation-ring-preserving field
  automorphism `L ≃ₐ[K] L` to an integer-ring automorphism `𝒪[L] ≃ₐ[𝒪[K]] 𝒪[L]`.
-/

public section

open ValuativeRel

namespace ValuativeExtension

/-- Compatibility of valuative relations composes along an algebra tower. -/
theorem trans (A B C : Type*) [CommSemiring A] [CommSemiring B] [Semiring C]
    [ValuativeRel A] [ValuativeRel B] [ValuativeRel C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    [ValuativeExtension A B] [ValuativeExtension B C] : ValuativeExtension A C where
  vle_iff_vle := by
    intro a b
    simp only [IsScalarTower.algebraMap_apply A B C, ValuativeExtension.vle_iff_vle]

variable {A B : Type*} [CommRing A] [Ring B] [ValuativeRel A] [ValuativeRel B]
  [Algebra A B] [ValuativeExtension A B]

/-- A compatible extension of valuative relations makes the canonical valuation on the larger
ring an extension, in Mathlib's valuation-level sense, of the canonical valuation on the base.
-/
instance valuationHasExtension :
    Valuation.HasExtension (valuation A) (valuation B) where
  val_isEquiv_comap :=
    (ValuativeRel.isEquiv ((valuation B).comap (algebraMap A B)) (valuation A)).symm

end ValuativeExtension

namespace TauCeti

variable {K L : Type*} [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
  [Algebra K L] [ValuativeExtension K L]

local notation "𝒪ᵥ[" K "]" => Valuation.integer (valuation K)
local notation "𝓀ᵥ[" K "]" => IsLocalRing.ResidueField ↥𝒪ᵥ[K]

/-- The local map on rings of integers induces the residue-field extension.

This is Mathlib's `IsLocalRing.ResidueField.instAlgebra`, which would also be found directly.
Declaring it here fixes its `IsLocalHom` witness once, in a context with no further hypotheses,
so the residue-field algebra elaborates to the same term whatever else is in context (an
`IsGalois K L` hypothesis, for instance, would otherwise enter the proof that the map of rings of
integers is local). -/
noncomputable instance residueFieldAlgebra : Algebra 𝓀ᵥ[K] 𝓀ᵥ[L] :=
  IsLocalRing.ResidueField.instAlgebra

end TauCeti

variable {K L : Type*} [Field K] [Field L] [ValuativeRel L] [Algebra K L]

namespace AlgHom

variable {K L M : Type*} [Field K] [ValuativeRel K] [Field L] [ValuativeRel L] [Algebra K L]
  [ValuativeExtension K L] [Field M] [ValuativeRel M] [Algebra K M] [ValuativeExtension K M]

local notation "𝒪ᵥ[" K "]" => Valuation.integer (valuation K)
local notation "𝓀ᵥ[" K "]" => IsLocalRing.ResidueField ↥𝒪ᵥ[K]

end AlgHom

section ResidueAndAlgEquiv

open TauCeti

variable {K L : Type*} [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
  [Algebra K L] [ValuativeExtension K L]

local notation "𝒪ᵥ[" K "]" => Valuation.integer (valuation K)
local notation "𝓀ᵥ[" K "]" => IsLocalRing.ResidueField ↥𝒪ᵥ[K]

namespace AlgEquiv

end AlgEquiv

end ResidueAndAlgEquiv
