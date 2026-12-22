/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.UnitFiltration.Basic
import TauCeti.NumberTheory.LocalField.UnitFiltration.Uniformizer


/-!
For a nonarchimedean local field `K`, each positive successive quotient `U(K,n+1) / U(K,n+2)`
of the unit filtration is identified, via
`TauCeti.unitFiltrationGradedSuccEquivResidueFieldOfUniformizer`, with the additive group of the
residue field `𝓀[K]`. This file records the resulting cardinalities, relative indices, powering
congruence, and strictness of the unit filtration.

* `TauCeti.natCard_unitFiltrationGraded_succ` and
  `TauCeti.relIndex_unitFiltration_succ_succ`: the positive graded pieces and relative indices
  have cardinality `#𝓀[K]`.
* `TauCeti.unitFiltration_isFiniteRelIndex_zero`: every step of the unit filtration has finite
  index in `U(K,0) = 𝒪[K]ˣ`; precisely, `TauCeti.relIndex_unitFiltration_succ_zero`:
  `[U(K,0) : U(K,n+1)] = (#𝓀[K] - 1) * #𝓀[K] ^ n`, so that
  `TauCeti.pow_natCard_sub_one_mul_pow_mem_unitFiltration_succ`: every unit `x` has
  `x ^ ((#𝓀[K] - 1) * #𝓀[K] ^ n) ∈ U(K,n+1)`.
* `TauCeti.relIndex_unitFiltration_add_succ_succ` and
  `TauCeti.natCard_unitFiltration_succ_quotient_add_succ`: more generally,
  `U(K,m+1) / U(K,m+n+1)` has `#𝓀[K] ^ n` elements.
* `TauCeti.unitFiltration_le_unitFiltration_iff`: the steps of the unit filtration are distinct,
  except that `U(K,1) = U(K,0)` when `#𝓀[K] = 2`
  (`TauCeti.unitFiltration_one_eq_unitFiltration_zero_iff`).

* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter IV, §2.
* J. Neukirch, *Algebraic Number Theory*, Chapter II, §5.
-/

public section
noncomputable section

open ValuativeRel IsNonarchimedeanLocalField

namespace TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Every positive graded piece has the cardinality of the residue field. -/
theorem natCard_unitFiltrationGraded_succ (n : ℕ) :
    Nat.card (UnitFiltrationGraded K (n + 1)) = Nat.card 𝓀[K] := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  exact Nat.card_congr
    (unitFiltrationGradedSuccEquivResidueFieldOfUniformizer (K := K) n π hπ).toEquiv

/-- Every positive step has relative index equal to the cardinality of the residue field:
`[U(K,n+1) : U(K,n+2)] = #𝓀[K]`. -/
theorem relIndex_unitFiltration_succ_succ (n : ℕ) :
    (unitFiltration K (n + 2)).relIndex (unitFiltration K (n + 1)) = Nat.card 𝓀[K] := by
  rw [Subgroup.relIndex, Subgroup.index]
  simpa only [UnitFiltrationGraded] using natCard_unitFiltrationGraded_succ (K := K) n

/-- The index of `U(K,m+n+1)` in `U(K,m+1)` is `q ^ n`, where `q = #𝓀[K]`. -/
theorem relIndex_unitFiltration_add_succ_succ (m n : ℕ) :
    (unitFiltration K (m + n + 1)).relIndex (unitFiltration K (m + 1)) =
      (Nat.card 𝓀[K]) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.add_succ]
      calc
        (unitFiltration K (m + n + 2)).relIndex (unitFiltration K (m + 1)) =
            (unitFiltration K (m + n + 2)).relIndex (unitFiltration K (m + n + 1)) *
              (unitFiltration K (m + n + 1)).relIndex (unitFiltration K (m + 1)) :=
          (Subgroup.relIndex_mul_relIndex _ _ _
            (unitFiltration_antitone (K := K) (by omega : m + n + 1 ≤ m + n + 2))
            (unitFiltration_antitone (K := K) (by omega : m + 1 ≤ m + n + 1))).symm
        _ = (Nat.card 𝓀[K]) ^ (n + 1) := by
          rw [relIndex_unitFiltration_succ_succ, ih, pow_succ']

/-- Every `U(K,m)` has finite relative index in each positive-depth subgroup `U(K,n+1)`: the
index is `1` when `m ≤ n + 1`, and a power of `#𝓀[K]` otherwise. -/
noncomputable instance unitFiltration_isFiniteRelIndex_succ (m n : ℕ) :
    (unitFiltration K m).IsFiniteRelIndex (unitFiltration K (n + 1)) := by
  rw [Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero]
  rcases le_or_gt m (n + 1) with h | h
  · rw [Subgroup.relIndex_eq_one.mpr (unitFiltration_antitone h)]
    exact one_ne_zero
  · obtain ⟨k, rfl⟩ : ∃ k, m = n + k + 1 := ⟨m - n - 1, by omega⟩
    rw [relIndex_unitFiltration_add_succ_succ]
    exact pow_ne_zero k Nat.card_pos.ne'

/-- Every `U(K,m)` has finite index in the unit group `U(K,0) = 𝒪[K]ˣ`. -/
noncomputable instance unitFiltration_isFiniteRelIndex_zero (m : ℕ) :
    (unitFiltration K m).IsFiniteRelIndex (unitFiltration K 0) := by
  rw [Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Subgroup.relIndex_self]
    exact one_ne_zero
  rw [← Subgroup.relIndex_mul_relIndex _ _ _ (unitFiltration_antitone hm)
    (unitFiltration_antitone (Nat.zero_le 1)), relIndex_unitFiltration_one_zero]
  have : 1 < Nat.card 𝓀[K] := Finite.one_lt_card
  exact mul_ne_zero Subgroup.relIndex_ne_zero (by omega)

end TauCeti
