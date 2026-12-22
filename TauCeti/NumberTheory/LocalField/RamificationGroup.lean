/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.NumberTheory.LocalField.GaloisAction
public import TauCeti.NumberTheory.LocalField.InertiaDegree
public import TauCeti.NumberTheory.LocalField.RamificationIndex
public import TauCeti.NumberTheory.RamificationInertia.Galois
public import TauCeti.RingTheory.LocalRing.RamificationGroup.Basic
import TauCeti.GroupTheory.Index.Basic
import Backport.Mathlib.Topology.Algebra.ValuativeRel.Completion
import Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology
import TauCeti.RingTheory.Valuation.ValuativeRel.Extension
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Backport.Patch.Mathlib.RingTheory.Valuation.ValuativeRel.Basic
public import Backport.Patch.Mathlib.Topology.UniformSpace.Equiv


/-!
For a finite Galois extension `L/K` of nonarchimedean local fields, the canonical lower
ramification group consists of automorphisms acting trivially on the integer ring modulo
the `(i + 1)`-st power of its maximal ideal. The integer index is total: at `i ≤ -1` the
group is the full Galois group.

This is the local field specialization of `TauCeti.IsLocalRing.ramificationGroup`. Besides the
integer-indexed filtration, the file provides the real indexing `G_u = G_{⌈u⌉}` on which the
Herbrand function is built, the largest jump of the filtration, and its compatibility with the
subgroup `Gal(L/K') ≤ Gal(L/K)` of a tower `L/K'/K`.

* `TauCeti.LocalFieldsRamification.lowerRamificationGroup K L i`: the `i`-th lower-numbering
  ramification group of `L/K`.
* `TauCeti.LocalFieldsRamification.lowerRamificationGroupReal K L u`: the same filtration indexed
  by `u : ℝ` through the ceiling.
* `TauCeti.LocalFieldsRamification.LowerJump K L u`: a strict break of the lower filtration.
* `TauCeti.LocalFieldsRamification.largestLowerJump K L`: for a nontrivial Galois group, the
  largest index `t` with `G_t ≠ 1`; it is `-1` by convention when the Galois group is trivial.

* `TauCeti.LocalFieldsRamification.mem_lowerRamificationGroup_iff`: the defining congruence
  `σ • x ≡ x mod 𝔪 ^ (i + 1)` on `𝒪[L]`, and
  `TauCeti.LocalFieldsRamification.mem_lowerRamificationGroup_iff_le_lowerIndex`: its reading
  `i + 1 ≤ i(σ)` on Serre's lower index `TauCeti.IsLocalRing.lowerIndex`.
* `TauCeti.LocalFieldsRamification.lowerRamificationGroup_eq_top_of_le_neg_one`,
  `TauCeti.LocalFieldsRamification.lowerRamificationGroup_zero` and
  `TauCeti.LocalFieldsRamification.lowerRamificationGroup_antitone`: the filtration is `⊤` below
  `0`, starts with the inertia group of the maximal ideal, and decreases.
* `TauCeti.LocalFieldsRamification.lowerRamificationGroup_natCast`: at a nonnegative index it is
  `Ideal.ramificationGroup` of the maximal ideal of `𝒪[L]`.
* `TauCeti.LocalFieldsRamification.lowerRamificationGroup_zero_eq_map_inertiaSubgroup`: `G_0` is
  Mathlib's `ValuationSubring.inertiaSubgroup` of the valuation subring of `L`.
* `TauCeti.LocalFieldsRamification.natCard_lowerRamificationGroup_zero` and
  `TauCeti.LocalFieldsRamification.index_lowerRamificationGroup_zero`: `#G_0 = e(L/K)` and
  `[Gal(L/K) : G_0] = f(L/K)`.
* `TauCeti.LocalFieldsRamification.lowerRamificationGroup_zero_eq_top_iff`: `G_0` is the whole
  Galois group exactly when `L/K` is totally ramified.
* `TauCeti.LocalFieldsRamification.instNormalLowerRamificationGroup`: each `G_i` is normal.
* `TauCeti.LocalFieldsRamification.exists_forall_lowerRamificationGroup_eq_bot`,
  `TauCeti.LocalFieldsRamification.lowerRamificationGroup_eq_bot_iff`, and
  `TauCeti.LocalFieldsRamification.lowerRamificationGroup_toNat_largestLowerJump_add_one`:
  `G_i = 1` for large `i`, precisely for `i` past the largest jump when the Galois group is
  nontrivial; `TauCeti.LocalFieldsRamification.exists_forall_lowerRamificationGroup_natCast_eq_bot`
  is the first statement at natural indices.
* `TauCeti.LocalFieldsRamification.lowerRamificationGroupReal_eq_of_sub_one_lt_of_le`: the real
  indexing is constant on each interval `(i - 1, i]`.
* `TauCeti.LocalFieldsRamification.mem_lowerRamificationGroupReal_iff_of_lowerIndex_eq`: when
  `i(σ) = n` is finite, `σ ∈ G_u ↔ u ≤ n - 1`.
* `TauCeti.LocalFieldsRamification.lowerRamificationGroupReal_eq_bot_iff`: for a nontrivial
  Galois group, `G_u = 1` exactly for real `u` past the largest jump.
* `TauCeti.LocalFieldsRamification.lowerJump_eq_intCast`: every lower break has an integer index.
* `TauCeti.LocalFieldsRamification.lowerJump_intCast_iff`: an integer is a lower break exactly
  when the adjacent lower groups differ.
* `TauCeti.LocalFieldsRamification.map_restrictScalarsHom_lowerRamificationGroup`: for a tower
  `L/K'/K`, the filtration of `H = Gal(L/K')` is `H ∩ G_i`.
* `TauCeti.LocalFieldsRamification.comap_algAutCongr_lowerRamificationGroup_of_vle_iff`,
  `TauCeti.LocalFieldsRamification.map_algAutCongr_lowerRamificationGroup`, and
  `TauCeti.LocalFieldsRamification.map_autCongr_lowerRamificationGroup`: transport of the lower
  filtration along valuation-preserving or base-continuous ring equivalences and `K`-algebra
  equivalences.
* `TauCeti.LocalFieldsRamification.lowerRamificationGroupReal_eq_ramificationGroupReal` and
  `TauCeti.LocalFieldsRamification.lowerJump_iff_isLocalRingLowerJump`: agreement with the
  `TauCeti.IsLocalRing` lower filtration and lower breaks on `𝒪[L]`.
* `TauCeti.LocalFieldsRamification.ramificationGroup_integerRing_eq_integralClosure`:
  agreement of the lower filtration on `𝒪[L]` with that on `integralClosure 𝒪[K₀] L` for
  `K₀ ⊆ K ⊆ L`.

* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter IV, §1.
-/

public section
noncomputable section

open ValuativeRel

namespace TauCeti.LocalFieldsRamification

section

variable (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
  [Module.Finite K L]

/-- The lower-numbering ramification group of a finite extension of local fields. -/
def lowerRamificationGroup (i : ℤ) : Subgroup (L ≃ₐ[K] L) :=
  TauCeti.IsLocalRing.ramificationGroup (L ≃ₐ[K] L) 𝒪[L] i

/-- The local-field filtration is the ramification filtration of its integer ring. -/
theorem lowerRamificationGroup_def (i : ℤ) :
    lowerRamificationGroup K L i =
      TauCeti.IsLocalRing.ramificationGroup (L ≃ₐ[K] L) 𝒪[L] i :=
  (rfl)

/-- The zeroth lower ramification group is the inertia group of the maximal ideal of `𝒪[L]`. -/
theorem lowerRamificationGroup_zero :
    lowerRamificationGroup K L 0 = Ideal.inertia (L ≃ₐ[K] L) (IsLocalRing.maximalIdeal 𝒪[L]) := by
  rw [lowerRamificationGroup_def, TauCeti.IsLocalRing.ramificationGroup_zero_eq_inertia]

/-- Every lower ramification group is normal in the Galois group. -/
instance instNormalLowerRamificationGroup (i : ℤ) : (lowerRamificationGroup K L i).Normal := by
  rw [lowerRamificationGroup_def]
  infer_instance

/-- **The inertia group has order the ramification index**: `#G_0 = e(L/K)`. -/
theorem natCard_lowerRamificationGroup_zero [IsGalois K L] :
    Nat.card (lowerRamificationGroup K L 0) = ramificationIndex K L := by
  have hunder : 𝓂[L].under 𝒪[K] = 𝓂[K] := Ideal.LiesOver.over.symm
  have hfinite : Finite (𝒪[K] ⧸ 𝓂[K]) := inferInstanceAs (Finite 𝓀[K])
  let _ : Finite (𝒪[K] ⧸ 𝓂[L].under 𝒪[K]) := hunder.symm ▸ hfinite
  let _ : Finite (𝓂[L].under 𝒪[K]).ResidueField := inferInstance
  let _ := Fintype.ofFinite (𝓂[L].under 𝒪[K]).ResidueField
  let _ : PerfectField (𝓂[L].under 𝒪[K]).ResidueField := inferInstance
  rw [lowerRamificationGroup_zero, Ideal.card_inertia_eq_ramificationIdx 𝒪[K] (L ≃ₐ[K] L) 𝓂[L],
    ramificationIndex_eq_ramificationIdx]

/-! ### Comparison with Mathlib's inertia subgroup of a valuation subring -/

/-! ### Eventual triviality and the largest jump -/

/-! ### Real indexing -/

/-! ### Breaks of the lower filtration -/

/-! ### Compatibility with subgroups

For a tower `L/K'/K`, the group `Gal(L/K')` is the subgroup `H` of `Gal(L/K)` fixing `K'`, embedded
by `AlgEquiv.restrictScalarsHom`. Its lower filtration is the trace of that of `L/K`:
`H_i = H ∩ G_i`. -/

section Tower

variable (K' : Type*) [Field K'] [ValuativeRel K'] [TopologicalSpace K']
  [IsNonarchimedeanLocalField K'] [Algebra K K'] [Algebra K' L] [IsScalarTower K K' L]
  [ValuativeExtension K' L] [Module.Finite K' L]

end Tower

/-! ### Transport along ring and algebra equivalences -/

section Transport

section RingEquiv

variable {K L} {K' L' : Type*}
  [Field K'] [ValuativeRel K'] [TopologicalSpace K'] [IsNonarchimedeanLocalField K']
  [Field L'] [ValuativeRel L'] [TopologicalSpace L'] [IsNonarchimedeanLocalField L']
  [Algebra K' L'] [ValuativeExtension K' L'] [Module.Finite K' L']

end RingEquiv

section AlgEquiv

variable {K L} {L' : Type*}
  [Field L'] [ValuativeRel L'] [TopologicalSpace L'] [IsNonarchimedeanLocalField L']
  [Algebra K L'] [ValuativeExtension K L'] [Module.Finite K L']

end AlgEquiv

end Transport

end

section IntegralClosure

end IntegralClosure

end TauCeti.LocalFieldsRamification
