/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck, The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import TauCeti.GroupTheory.Index.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
public import Backport.Patch.Mathlib.FieldTheory.IntermediateField.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic


/-!
The algebraic maps connecting the matrix groups of the modular theory to `PSL(2, ℝ)`:

* `sl2zToPSL2R : SL(2, ℤ) →* PSL(2, ℝ)` — cast entries to `ℝ`, then project; its kernel is
  the center of `SL(2, ℤ)` (`sl2zToPSL2R_ker`), since an integer matrix casts to a real
  scalar matrix iff it is itself scalar. In particular it identifies `g` and `-g`
  (`sl2zToPSL2R_neg`).
* `psl2zToPSL2R : PSL(2, ℤ) →* PSL(2, ℝ)` — the injective descent
  (`psl2zToPSL2R_injective`); both maps have the same range
  (`TauCeti.range_sl2zToPSL2R_eq_range_psl2zToPSL2R`), the projection of the image of `SL(2, ℤ)`
  in `SL(2, ℝ)` (`TauCeti.range_psl2zToPSL2R_eq_map_range`), so the image of every subgroup of
  `SL(2, ℤ)` lies in that range (`Subgroup.map_sl2zToPSL2R_le_range_psl2zToPSL2R`).
* The image of `H ≤ SL(2, ℤ)` has index `[SL(2, ℤ) : ±H]` in the level-one group
  (`Subgroup.relIndex_map_sl2zToPSL2R`). When `H` is normal, its image is normalized by the image
  of `SL(2, ℤ)` (`Subgroup.conjAct_sl2zToPSL2R_smul_map`), so it is a normal subgroup of the
  level-one group (`Subgroup.normal_subgroupOf_map_sl2zToPSL2R`).
* `TauCeti.pslS : PSL(2, ℝ)` — the image of `ModularGroup.S` (`pslS_eq_mk`), squaring to the
  identity (`pslS_mul_self`, `pslS_inv`).

The determinant-one rescaling of real matrices of positive determinant, `Matrix.GLPos.toSL` and
`Matrix.GLPos.toPSL`, is in `TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.GLPos`.

The actions of these groups on the upper half-plane, and the compatibility of these maps
with them, are in `TauCeti/Analysis/Complex/UpperHalfPlane/PSL/Action.lean`.

`sl2zToPSL2R` and `psl2zToPSL2R` are split out of the AINTLIB
`LeanModularForms` port (`LeanModularForms/Modularforms/PSL2Action.lean`,
<https://github.com/CBirkbeck/AINTLIB/tree/main/projects/LeanModularForms>); `pslS` is not part
of that port. All are pure matrix-group algebra with no dependence on `ℍ`.
-/

public section

noncomputable section

open scoped MatrixGroups Pointwise

open Matrix.SpecialLinearGroup

/-- The lift `SL(2, ℤ) →* PSL(2, ℝ)`: cast `SL(2, ℤ)` entries to `ℝ` via
`SpecialLinearGroup.map (Int.castRingHom ℝ)`, then project to the `±I`-quotient. -/
def sl2zToPSL2R : SL(2, ℤ) →* PSL(2, ℝ) :=
  (QuotientGroup.mk' (Subgroup.center SL(2, ℝ))).comp
    (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ))

@[simp] theorem sl2zToPSL2R_apply (g : SL(2, ℤ)) :
    sl2zToPSL2R g =
      (↑(Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) g) : PSL(2, ℝ)) := (rfl)

private lemma map_intCast_entry (g : SL(2, ℤ)) (i j : Fin 2) :
    ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) g : SL(2, ℝ)) :
      Matrix (Fin 2) (Fin 2) ℝ) i j =
    (((g : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ℝ) := rfl

private lemma g_mem_center_of_map_intCast_mem_center (g : SL(2, ℤ))
    (hmem : (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) g : SL(2, ℝ)) ∈
      Subgroup.center SL(2, ℝ)) : g ∈ Subgroup.center SL(2, ℤ) := by
  rw [Matrix.SpecialLinearGroup.mem_center_iff] at hmem ⊢
  obtain ⟨r, hr_pow, hr_scalar⟩ := hmem
  have h_entry_R : ∀ i j, ((g : Matrix (Fin 2) (Fin 2) ℤ) i j : ℝ) =
      (Matrix.scalar (Fin 2) r) i j := fun i j ↦ by
    have h_ij := congr_fun (congr_fun hr_scalar i) j
    rw [map_intCast_entry] at h_ij
    exact h_ij.symm
  set z : ℤ := (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0
  have hr_z : (z : ℝ) = r := by
    have h00 := h_entry_R 0 0
    rwa [Matrix.scalar_apply, Matrix.diagonal_apply_eq] at h00
  have h_diag : ∀ i, (g : Matrix (Fin 2) (Fin 2) ℤ) i i = z := fun i ↦ by
    have h_iR : (((g : Matrix _ _ ℤ) i i : ℤ) : ℝ) = (z : ℝ) := by
      have hii := h_entry_R i i
      rw [Matrix.scalar_apply, Matrix.diagonal_apply_eq] at hii
      rw [hii, ← hr_z]
    exact_mod_cast h_iR
  have h_off : ∀ i j, i ≠ j → (g : Matrix (Fin 2) (Fin 2) ℤ) i j = 0 := fun i j hij ↦ by
    have h_R : (((g : Matrix _ _ ℤ) i j : ℤ) : ℝ) = 0 := by
      have hij' := h_entry_R i j
      rwa [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hij] at hij'
    exact_mod_cast h_R
  have hz_sq : z ^ 2 = 1 := by
    have hz_sq_R : (z : ℝ) ^ 2 = 1 := by
      rw [hr_z]
      simpa [Fintype.card_fin] using hr_pow
    exact_mod_cast hz_sq_R
  refine ⟨z, by simpa [Fintype.card_fin] using hz_sq, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [Matrix.scalar_apply, Matrix.diagonal_apply_eq, h_diag]
  · rw [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hij, h_off i j hij]

private lemma map_intCast_mem_center_of_g_mem_center (g : SL(2, ℤ))
    (hmem : g ∈ Subgroup.center SL(2, ℤ)) :
    (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) g : SL(2, ℝ)) ∈
      Subgroup.center SL(2, ℝ) := by
  rw [Matrix.SpecialLinearGroup.mem_center_iff] at hmem ⊢
  obtain ⟨z, hz_pow, hz_scalar⟩ := hmem
  refine ⟨(z : ℝ), by exact_mod_cast hz_pow, ?_⟩
  ext i j
  have h_ij := congr_fun (congr_fun hz_scalar i) j
  rw [map_intCast_entry]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.scalar_apply, Matrix.diagonal_apply_eq] at h_ij ⊢
    exact_mod_cast h_ij
  · rw [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hij] at h_ij ⊢
    exact_mod_cast h_ij

/-- The kernel of `sl2zToPSL2R` is the center of `SL(2, ℤ)`: an integer matrix
casts to a real scalar matrix iff it is itself a scalar matrix. -/
theorem sl2zToPSL2R_ker : sl2zToPSL2R.ker = Subgroup.center SL(2, ℤ) := by
  ext g
  simp only [MonoidHom.mem_ker, sl2zToPSL2R_apply, QuotientGroup.eq_one_iff]
  exact ⟨g_mem_center_of_map_intCast_mem_center g, map_intCast_mem_center_of_g_mem_center g⟩

/-- The descended hom `PSL(2, ℤ) →* PSL(2, ℝ)`. `sl2zToPSL2R` factors through
`PSL(2, ℤ) = SL(2, ℤ) ⧸ center SL(2, ℤ)` since integer scalar matrices map into
`center SL(2, ℝ)`. -/
def psl2zToPSL2R : PSL(2, ℤ) →* PSL(2, ℝ) :=
  QuotientGroup.lift (Subgroup.center SL(2, ℤ)) sl2zToPSL2R fun x hx ↦ by
    rwa [sl2zToPSL2R_ker]

@[simp] theorem psl2zToPSL2R_mk (g : SL(2, ℤ)) :
    psl2zToPSL2R (↑g : PSL(2, ℤ)) = sl2zToPSL2R g :=
  QuotientGroup.lift_mk' _ _ g

/-- `psl2zToPSL2R` is injective: its kernel is the image of
`sl2zToPSL2R.ker = center SL(2, ℤ)` under the `PSL(2, ℤ)`-projection, which is `⊥`. -/
theorem psl2zToPSL2R_injective : Function.Injective psl2zToPSL2R :=
  QuotientGroup.injective_lift_iff _ _ _ |>.2 sl2zToPSL2R_ker.symm

namespace TauCeti

end TauCeti

namespace Subgroup

variable (H : Subgroup SL(2, ℤ))

end Subgroup

namespace ModularGroup

end ModularGroup

namespace TauCeti

-- The body of `pslS` is not `@[expose]`d, so modules importing this one rewrite through this
-- equation (e.g. `PSL/Action.lean`'s `pslS_smul`) rather than unfolding the definition.

end TauCeti
