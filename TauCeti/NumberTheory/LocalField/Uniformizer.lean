/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.NormalizedValuation
public import Mathlib.RingTheory.Valuation.Basic
public import Backport.Patch.Mathlib.RingTheory.Valuation.Basic


/-!
This file records the uniformizer predicate for a nonarchimedean local field.  It is formulated
on `Kˣ`, where the normalized valuation is defined.  The characterization below connects it with
the irreducible elements of the ring of integers, the convention used by the local-fields
infrastructure.

An element of `𝒪[K]` with the valuation of an irreducible element is itself irreducible
(`TauCeti.irreducible_of_valuation_eq`); this does not need `K` to be a local field.

The last result only needs `𝒪[K]` to be a discrete valuation ring. It recognises uniformizers
without choosing one: an element of `𝒪[K]` has valuation at least that of every element of
valuation below `1` exactly when it does not lie in `𝓂[K] ^ 2`
(`TauCeti.forall_valuation_le_iff_notMem_maximalIdeal_sq`); for an element of `𝓂[K]` this says it
has the valuation of a uniformizer.

Mathlib names that valuation without choosing an element: `ValuativeRel.uniformizer K` is the
largest value below `1`, and its integer powers decrease (`TauCeti.uniformizer_zpow_anti`). An
irreducible element of `𝒪[K]` has this valuation
(`TauCeti.valuation_eq_uniformizer_of_irreducible`), for any valued field with a discrete value
group. In a nonarchimedean local field the valuation of a unit `x` is therefore
`uniformizer K ^ v_K(x)` (`TauCeti.valuation_eq_uniformizer_zpow`), and the closed balls
`{x | valuation K x ≤ uniformizer K ^ m}`, the fractional ideals `𝓂[K] ^ m` for `m : ℤ`, form a
neighbourhood basis of `0` (`TauCeti.hasBasis_nhds_zero_valuation_le_uniformizer_zpow`). As
additive subgroups (`Valuation.leAddSubgroup`) these balls are compact
(`TauCeti.isCompact_leAddSubgroup`), they decrease as `m` grows
(`TauCeti.leAddSubgroup_uniformizer_zpow_antitone`), and every compact subset of `K` lies in one
of them (`IsCompact.exists_subset_setOf_valuation_le_uniformizer_zpow`).
-/

public section
noncomputable section

open Set Filter
open scoped WithZero Pointwise Topology
open ValuativeRel IsNonarchimedeanLocalField

namespace TauCeti

variable {K : Type*} [Field K] [ValuativeRel K]

section LocalField

variable [TopologicalSpace K] [IsNonarchimedeanLocalField K]

variable (K) in
/-- A uniformizer is a nonzero field element whose normalized valuation is one. -/
def IsUniformizer (π : Kˣ) : Prop :=
  normalizedValuation K π = Multiplicative.ofAdd 1

@[simp]
theorem isUniformizer_def (π : Kˣ) :
    IsUniformizer (K := K) π ↔ normalizedValuation K π = Multiplicative.ofAdd 1 := by
  rfl

variable (K) in
/-- A field unit is a uniformizer iff its underlying element is the image of an irreducible
element of the ring of integers. -/
theorem isUniformizer_iff_exists_irreducible (π : Kˣ) :
    IsUniformizer (K := K) π ↔ ∃ ϖ : 𝒪[K], Irreducible ϖ ∧ (ϖ : K) = (π : K) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (𝒪[K])
  have hϖval : Ring.ordFrac 𝒪[K] (ϖ : K) = WithZero.exp 1 := by
    exact Ring.ordFrac_irreducible hϖ
  constructor
  · intro hπ
    have hπval : Ring.ordFrac 𝒪[K] (π : K) = WithZero.exp 1 := by
      rw [← normalizedValuationWithZero_eq_ordFrac, normalizedValuationWithZero_coe, hπ]
      simp only [WithZero.exp_eq_coe_ofAdd]
    obtain ⟨u, hu⟩ := Ring.associated_of_ordFrac_eq (R := 𝒪[K]) (π : K) (ϖ : K)
      (hπval.trans hϖval.symm)
    let ϖ' : 𝒪[K] := (↑(u⁻¹) : 𝒪[K]) * ϖ
    have hϖ' : Irreducible ϖ' := by
      have huassoc : Associated ϖ ϖ' := ⟨u⁻¹, by simp [ϖ', mul_comm]⟩
      exact huassoc.irreducible hϖ
    refine ⟨ϖ', hϖ', ?_⟩
    have hu_cancel :
        ((↑(u⁻¹) : 𝒪[K]) : K) * ((u : K) * (π : K)) = (π : K) := by
      rw [← mul_assoc]
      have hu_inv :
        ((↑(u⁻¹) : 𝒪[K]) : K) * ((u : 𝒪[K]) : K) = 1 := by
        have hu_inv' := congrArg (fun x : 𝒪[K] => (x : K)) (Units.inv_mul u)
        simpa only [Subring.coe_mul, Subring.coe_one] using hu_inv'
      rw [hu_inv, one_mul]
    dsimp only [ϖ']
    rw [Subring.coe_mul, ← hu, Units.smul_def]
    have hu_coe : algebraMap 𝒪[K] K (u : 𝒪[K]) = (u : K) := by rfl
    simpa only [Algebra.smul_def, hu_coe] using hu_cancel
  · rintro ⟨ϖ, hϖ, hϖπ⟩
    have hπϖ : π = Units.mk0 (ϖ : K) (fun h => hϖ.ne_zero (Subtype.ext h)) := by
      apply Units.ext
      exact hϖπ.symm
    rw [isUniformizer_def, hπϖ, normalizedValuation_irreducible hϖ]

variable (K) in
/-- Uniformizers exist in every nonarchimedean local field. -/
theorem exists_isUniformizer : ∃ π : Kˣ, IsUniformizer (K := K) π := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (𝒪[K])
  refine ⟨Units.mk0 (ϖ : K) (fun h => hϖ.ne_zero (Subtype.ext h)), ?_⟩
  exact (isUniformizer_iff_exists_irreducible K _).2 ⟨ϖ, hϖ, rfl⟩

end LocalField

section DiscreteValuationRing

variable [IsDiscreteValuationRing 𝒪[K]]

end DiscreteValuationRing

end TauCeti
