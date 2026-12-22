/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Action.Invariant
public import TauCeti.NumberTheory.LocalField.Teichmuller
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Basic
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Uniformizer
public import TauCeti.RingTheory.DiscreteValuationRing.UnitFiltration
public import TauCeti.RingTheory.LocalRing.RamificationGroup.Graded
public import TauCeti.RingTheory.Invariant.Basic
public import TauCeti.RingTheory.LocalRing.FixedPoints.Basic
import TauCeti.NumberTheory.LocalField.Units.Decomposition
import TauCeti.RingTheory.LocalRing.RamificationGroup.Basic
import TauCeti.RingTheory.LocalRing.UnitFiltration
import TauCeti.RingTheory.Valuation.ValuativeRel.Action
public import Backport.Patch.Mathlib.Algebra.Ring.Subsemiring.Defs
public import Backport.Patch.Mathlib.Logic.Equiv.Prod


/-!
Let `L` be a nonarchimedean local field and let a group `G` act on `L` by ring automorphisms
preserving the ring of integers, so that both the ramification filtration
`G_i = TauCeti.IsLocalRing.ramificationGroup G 𝒪[L] i` and the ambient-field unit filtration
`U(L,i) = TauCeti.unitFiltration L i` are defined. The motivating case is the Galois group
`L ≃ₐ[K] L` of a finite extension of local fields, for which
`TauCeti.integerRingIsInvariantSubring` supplies the invariance hypothesis.

The general discrete-valuation-ring unit-filtration comparison (`uniformizerRatio` and the graded
embeddings `G_i / G_{i+1} →* UnitFiltrationGraded 𝒪[L] i`) lives in
`TauCeti.RingTheory.DiscreteValuationRing.RamificationGroup`, while the general local-ring tame
character `TauCeti.IsLocalRing.tameCharacter G 𝒪[L]`, positive-depth residue coordinates
`TauCeti.IsLocalRing.ramificationGroupGradedToResidueField`, cyclicity, `p`-group, and Sylow
statements live in `TauCeti.RingTheory.LocalRing.RamificationGroup.Graded`. This file transports
the unit-filtration embeddings to the ambient-field unit filtration `U(L,i)` via
`TauCeti.unitFiltrationEquivInteger` and `TauCeti.unitFiltrationGradedEquivInteger`, records the
valuation and Teichmüller-lift statements specific to local fields, and specializes the general
`TauCeti.IsLocalRing` theorems to `𝒪[L]` over its `G`-fixed subalgebra (whose residue extension is
separable because `𝓀[L]` is finite).

* `TauCeti.uniformizerRatio`: the ratio `σ ϖ / ϖ`, as an element of `U(L,i)`.
* `TauCeti.ramificationGroupToUnitFiltrationGraded`: the homomorphism
  `G_i → U(L,i) / U(L,i+1)`, and
  `TauCeti.ramificationGroupGradedToUnitFiltrationGraded`: the induced embedding `θ_i` on
  `G_i / G_{i+1}`.

* `TauCeti.mem_ramificationGroup_natCast_iff_valuation_le`: the valuation form of the
  ramification filtration, `v(σ x - x) ≤ v(ϖ)^(i+1)` for every integer `x`.
* `TauCeti.ramificationGroupToUnitFiltrationGraded_eq_of_irreducible` and
  `TauCeti.ramificationGroupGradedToUnitFiltrationGraded_eq_of_irreducible`: independence of the
  choice of uniformizer.
* `TauCeti.smul_teichmullerLift_of_mem_ramificationGroup_zero`: `G_0` fixes every Teichmüller
  representative.
* `TauCeti.mem_ramificationGroup_natCast_iff_smul_sub_mem`: an element of `G_0` lies in `G_n`
  exactly when it moves a uniformizer by an element of `𝓂[L] ^ (n + 1)`.
* `TauCeti.smul_div_mem_unitFiltration`: for `σ ∈ G_i`, every ratio `σ y / y` lies in `U(L,i)`.
* `TauCeti.mem_ramificationGroup_one_of_valuation_pow_sub_one_lt_one`: an element of `G_0` lies in
  `G_1` once a `p`-power of `σ ϖ / ϖ` is congruent to `1`.
* `TauCeti.valuation_smul_div_pow_sub_one_lt_one`: if `σ ∈ G_0` fixes an element of valuation
  `v(a) ^ n`, then `(σ a / a) ^ n` is congruent to `1`.
* `TauCeti.ker_ramificationGroupToUnitFiltrationGraded` and
  `TauCeti.ramificationGroupGradedToUnitFiltrationGraded_injective`: the kernel is exactly
  `G_{i+1}`, and `θ_i` is injective.
* `TauCeti.isCyclic_ramificationGroupGraded_zero` and
  `TauCeti.card_ramificationGroupGraded_zero_dvd_card_residueField_sub_one`: the tame quotient
  is cyclic, of order dividing `q - 1`.
* `TauCeti.isPGroup_ramificationGroupGraded_natCast_succ` and
  `TauCeti.isPGroup_ramificationGroup`: the positive-depth graded pieces, and, for a faithful
  action with finite `G_0`, the positive-depth ramification groups, are `p`-groups.
* `TauCeti.not_dvd_index_ramificationGroup_one`: the index of `G_1` in `G_0` is prime to `p`.
* `TauCeti.natCard_ramificationGroup_one`: the order of `G_1` is the `p`-part of the order of `G_0`.
* `TauCeti.ramificationGroup_one_eq_bot_iff_not_dvd_card_ramificationGroup_zero`: `G_1` is
  trivial exactly when `p` does not divide `Nat.card G_0`, that is when `G_0` is finite of order
  prime to `p` (the tame case), since `Nat.card G_0 = 0` when `G_0` is infinite.

The ramification groups are indexed by `ℤ` and the unit filtration by `ℕ`. Every general statement
below therefore fixes a natural index `i` and reads the ramification group at `(i : ℤ)`. Since the
residue field `𝓀[L]` of a local field is finite, any group action on `𝒪[L]` has a separable residue
extension over its fixed subring, so the DVR injectivity results apply without specifying a base
field.

* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter IV, §2, Propositions 5 to 7.
-/

public section
noncomputable section

open ValuativeRel IsLocalRing IsNonarchimedeanLocalField TauCeti.IsLocalRing

namespace TauCeti

variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L]
variable {G : Type*} [Group G] [MulSemiringAction G L] [IsInvariantSubring G 𝒪[L]]
variable {ϖ : 𝒪[L]} {i : ℕ} {σ : G}

/-! ### The valuation form of the ramification filtration -/

/-! ### The ratio of a uniformizer -/

/-! ### The quotient homomorphism -/

/-! ### Teichmüller lifts and valuation criteria -/

/-- The residue field of `L` is separable over the residue field of the invariant subring of
`𝒪[L]`, because it is finite, hence perfect. So the invariant subring, which is local by
`TauCeti.FixedPoints.isLocalRing_subalgebra`, is a base ring for the uniformizer criterion
`TauCeti.IsLocalRing.mem_ramificationGroup_natCast_iff_smul_sub_mem` and the graded embeddings of
`TauCeti.RingTheory.LocalRing.RamificationGroup.Graded`. -/
instance instIsSeparableResidueFieldFixedPointsSubalgebra :
    Algebra.IsSeparable (ResidueField (FixedPoints.subalgebra ℤ 𝒪[L] G)) 𝓀[L] := by
  have : Finite (ResidueField (FixedPoints.subalgebra ℤ 𝒪[L] G)) :=
    Finite.of_injective _ (algebraMap _ 𝓀[L]).injective
  infer_instance

/-! ### The kernel and the embedding of the graded pieces -/

/-! ### The tame quotient -/

variable (G L) in
/-- **The tame quotient is cyclic**: the tame character `TauCeti.IsLocalRing.tameCharacterGraded`
embeds `G_0 / G_1` into the multiplicative group of the residue field, which is cyclic because the
residue field is finite. Unlike `TauCeti.IsLocalRing.isCyclic_ramificationGroupGraded_zero`, no
finiteness of `G_0 / G_1` is assumed. -/
theorem isCyclic_ramificationGroupGraded_zero :
    IsCyclic (RamificationGroupGraded G 𝒪[L] (0 : ℤ)) :=
  isCyclic_of_injective _
    (IsLocalRing.tameCharacterGraded_injective (G := G) (FixedPoints.subalgebra ℤ 𝒪[L] G))

/-! ### Wild inertia is a `p`-group -/

variable (G) in
/-- **The positive-depth ramification groups are `p`-groups**, for `p` the residue
characteristic, whenever the action is faithful and `G_0` is finite; in particular the wild
inertia group `G_1` is a `p`-group. This is the local-field case of
`TauCeti.IsLocalRing.isPGroup_ramificationGroup`. -/
theorem isPGroup_ramificationGroup (p : ℕ) [CharP 𝓀[L] p] [FaithfulSMul G 𝒪[L]]
    [Finite (ramificationGroup G 𝒪[L] 0)] {i : ℤ} (hi : 0 < i) :
    IsPGroup p (ramificationGroup G 𝒪[L] i) :=
  IsLocalRing.isPGroup_ramificationGroup G 𝒪[L] p hi

/-! ### Wild inertia as the Sylow subgroup of inertia -/

end TauCeti
