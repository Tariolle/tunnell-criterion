/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Teichmuller
public import TauCeti.NumberTheory.LocalField.Henselian
public import TauCeti.NumberTheory.LocalField.GaloisAction
public import TauCeti.RingTheory.Henselian.Teichmuller.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.SetTheory.Cardinal.Finite
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.FieldTheory.IntermediateField.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Backport.Patch.Mathlib.RingTheory.Valuation.Basic


/-!
For a nonarchimedean local field `K`, `TauCeti.teichmuller 𝒪[K]` is the canonical
multiplicative section `𝓀[K]ˣ →* 𝒪[K]ˣ`. This file adds its zero-preserving extension
`teichmullerLift K : 𝓀[K] →*₀ 𝒪[K]`, obtained from Mathlib's `Perfection.teichmuller₀`, and proves
that the two constructions agree on units. Both lifts are natural along an extension `L/K`:
the inclusion `𝒪[K] → 𝒪[L]` carries the Teichmüller representative of `a ∈ 𝓀[K]` to the
Teichmüller representative of the image of `a` in `𝓀[L]`. It also records that, for
`q = #𝓀[K]` and `f ≠ 0`, `q ^ f - 1` is a unit in `𝒪[K]`.

* `TauCeti.teichmullerLift`: the zero-preserving Teichmüller lift `𝓀[K] →*₀ 𝒪[K]`.

* `TauCeti.residue_teichmullerLift`: the lift is a section of reduction.
* `TauCeti.isUnit_natCast_natCard_pow_sub_one`: for `f ≠ 0`, `q ^ f - 1` is a unit in `𝒪[K]`.
* `TauCeti.exists_isPrimitiveRoot_natCard_residueField_sub_one`: `K` contains a primitive
  `(q - 1)`-st root of unity.
* `TauCeti.eq_teichmullerLift_iff`: an element of `𝒪[K]` is `teichmullerLift K a` exactly
  when it reduces to `a` and is fixed by the `q`-th power map.
* `TauCeti.teichmullerLift_unique`: it is the unique zero-preserving multiplicative section of
  reduction.
* `TauCeti.teichmullerLift_neg_one`: in odd residue characteristic the lift of `-1` is `-1`.
* `AlgEquiv.smul_teichmullerLift`: local-field automorphisms commute with the
  Teichmüller lift through their residue-field action.
* `TauCeti.algebraMap_teichmullerLift`: the Teichmüller lift is natural along an extension
  of local fields.

* J.-P. Serre, *Corps Locaux*, II §4.
* J. Neukirch, *Algebraic Number Theory*, II §5.
-/

public section

noncomputable section

open IsLocalRing ValuativeRel

namespace TauCeti

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

-- Provenance: this is the finite-residue-field specialization of Mathlib's
-- `Perfection.teichmuller₀`, using `PerfectionMap.id` to identify a perfect field with its
-- perfection.

/-- For `f ≠ 0`, `q ^ f - 1` is prime to the residue characteristic, so it is a unit in `𝒪[K]`;
here `q` is the cardinality of `𝓀[K]`. -/
theorem isUnit_natCast_natCard_pow_sub_one {f : ℕ} (hf : f ≠ 0) :
    IsUnit ((Nat.card 𝓀[K] ^ f - 1 : ℕ) : 𝒪[K]) := by
  let _ := Fintype.ofFinite 𝓀[K]
  rw [← residue_ne_zero_iff_isUnit, map_natCast,
    Nat.cast_sub (Nat.one_le_pow _ _ Nat.card_pos), Nat.cast_pow, Nat.card_eq_fintype_card,
    Nat.cast_card_eq_zero, zero_pow hf, Nat.cast_one, zero_sub, neg_ne_zero]
  exact one_ne_zero

/-- A nonarchimedean local field contains a primitive `(q - 1)`-st root of unity, where `q` is the
cardinality of its residue field: the Teichmüller lifts of the units of `𝓀[K]` are the `(q - 1)`-st
roots of unity of `K`, and `𝓀[K]ˣ` is cyclic. -/
theorem exists_isPrimitiveRoot_natCard_residueField_sub_one :
    ∃ ζ : K, IsPrimitiveRoot ζ (Nat.card 𝓀[K] - 1) := by
  have : NeZero (Nat.card 𝓀[K] - 1) := ⟨card_residueField_sub_one_ne_zero 𝒪[K]⟩
  refine card_rootsOfUnity_eq_iff_exists_isPrimitiveRoot.1 ?_
  rw [Nat.card_congr (rootsOfUnityAlgebraMulEquivUnitsResidueField 𝒪[K] K).toEquiv,
    Nat.card_units]

section Automorphism

variable {K L : Type*}
  [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]

end Automorphism

section Extension

variable {K L : Type*}
  [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L]

end Extension

end TauCeti
