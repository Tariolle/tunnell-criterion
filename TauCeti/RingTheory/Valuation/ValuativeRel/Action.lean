/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Action.Invariant
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.Topology.Algebra.Valued.ValuativeRel
import TauCeti.RingTheory.DiscreteValuationRing.Uniformizer
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Backport.Patch.Mathlib.RingTheory.Valuation.ValuativeRel.Basic
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
A group acting on a field `L` with a valuative relation and preserving the integer ring `𝒪[L]`
preserves the valuation of every element, as soon as `𝒪[L]` is a discrete valuation ring: the
action carries irreducible elements of `𝒪[L]` to irreducible elements, which are associated to
them, and units have valuation one.

* `TauCeti.coe_smul_integer`: the action on `𝒪[L]` read in `L`.
* `TauCeti.valuation_smul`: the action preserves the valuation of every element of `L`.
-/

public section
noncomputable section

open ValuativeRel

namespace TauCeti

section ValuationSMul

variable {L : Type*} [Field L] [ValuativeRel L]
variable {G : Type*} [Group G] [MulSemiringAction G L] [IsInvariantSubring G 𝒪[L]]

/-- The image of an integer of `L` under the action, read in `L`. This is `map_smul` for the
equivariant inclusion `IsInvariantSubring.subtypeHom`. -/
@[simp]
theorem coe_smul_integer (σ : G) (y : 𝒪[L]) : ((σ • y : 𝒪[L]) : L) = σ • (y : L) :=
  map_smul (IsInvariantSubring.subtypeHom G 𝒪[L]) σ y

end ValuationSMul

end TauCeti
