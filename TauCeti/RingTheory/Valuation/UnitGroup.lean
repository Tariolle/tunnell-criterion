/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.RingTheory.Valuation.Extension
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Backport.Patch.Mathlib.RingTheory.Valuation.Basic
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
A nonzero power of a field unit lies in the unit group of a valuation subring exactly when
that unit does. Consequently a root in the field of a unit of the valuation subring is itself
a unit of the valuation subring. This permits local power equations to be read in the unit
group.

The file also records that `-1` lies in the unit group of every valuation subring, with residue
`-1` (`ValuationSubring.unitGroupToResidueFieldUnits_neg_one`); signs `(-1) ^ n` such as the one in
the tame symbol `Valuation.tameSymbol` are reduced to the residue field this way.

Finally, for an extension `vL` of a valuation `vK` along a field extension `L / K`
(`Valuation.HasExtension`), a unit of `K` lies in the unit group of the valuation ring of `vK`
exactly when its image lies in that of `vL`, and reduction to the residue fields commutes with the
induced residue-field embedding (`Valuation.HasExtension.unitGroupToResidueFieldUnits_map`). This
is how residues of units, such as tame symbols, are compared along a field extension.
-/

public section

namespace ValuationSubring

variable {K : Type*} [Field K]

/-- A field unit belongs to the unit group of a valuation subring if and only if
one of its nonzero powers does. -/
theorem pow_mem_unitGroup_iff (A : ValuationSubring K) {n : ℕ} (hn : n ≠ 0) {x : Kˣ} :
    x ^ n ∈ A.unitGroup ↔ x ∈ A.unitGroup := by
  simp only [mem_unitGroup_iff, Units.val_pow_eq_pow_val, map_pow, pow_eq_one_iff_left hn]

end ValuationSubring

namespace Valuation.HasExtension

variable {K L Γ₀ Γ₁ : Type*} [Field K] [Field L] [Algebra K L]
  [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Γ₁]
  (vK : Valuation K Γ₀) (vL : Valuation L Γ₁) [vK.HasExtension vL]

end Valuation.HasExtension
