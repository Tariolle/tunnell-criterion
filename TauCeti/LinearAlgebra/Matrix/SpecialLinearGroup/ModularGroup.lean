/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Basic
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup


/-!
This module records the matrix of the standard modular-group generator `S` after scalar extension
from `SL₂(ℤ)` to `SL₂(R)`, writes it as a word in three transvections, and shows that `S` and
`U = T S` generate `SL₂(ℤ)`. It also makes explicit the right action `r ↦ r γ` of `S` and `T` on
row vectors over any ring, through the integer cast of the entries; the general composition laws
of that action are in `TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic`.

* `TauCeti.Matrix.SpecialLinearGroup.coe_modularGroup_S`: the scalar extension of
  `ModularGroup.S` has matrix `!![0, -1; 1, 0]`.
* `TauCeti.Matrix.SpecialLinearGroup.modularGroup_S_decompose`: over any commutative ring,
  `S = x₀₁(-1) x₁₀(1) x₀₁(-1)` is a word in three transvections, the word that defines the Weyl
  representative `n_r(-1)` of a rank-one Chevalley group.
* `TauCeti.Matrix.SpecialLinearGroup.mem_op_modularGroup_S_smul_diagonalTorus_iff`: the
  antidiagonal elements of `SL₂(R)` form the right coset `T S` of the diagonal torus.
* `TauCeti.Matrix.SpecialLinearGroup.closure_S_T_mul_S`: `S` and `T S` generate `SL₂(ℤ)`; this
  follows from Mathlib's `Matrix.SpecialLinearGroup.SL2Z_generators` for `S` and `T`, since
  `T = (T S) S⁻¹`.
* `TauCeti.Matrix.SpecialLinearGroup.apply_smul_eq_of_S_smul_of_T_smul`: a function on an
  `SL₂(ℤ)`-set that is invariant under `S` and `T` is invariant under all of `SL₂(ℤ)`.
* `TauCeti.Matrix.SpecialLinearGroup.eq_of_le_of_perm_S_T`: a subgroup `H ≤ K ≤ SL₂(ℤ)` equals `K`
  when a family `R i` (with `R 0 = 1` and meeting `K` only at `0`) has its left cosets `R i · H`
  permuted under left multiplication by `S` and `T`.

* `TauCeti.Matrix.SpecialLinearGroup.vecMul_map_modularGroup_S`,
  `TauCeti.Matrix.SpecialLinearGroup.vecMul_map_modularGroup_T`: `r S = (r₂, -r₁)` and
  `r T = (r₁, r₁ + r₂)`.
* `TauCeti.ModularGroup.mul_T_zpow_apply_apply_zero`,
  `TauCeti.ModularGroup.mul_T_zpow_apply_apply_one`, `TauCeti.ModularGroup.mul_S_apply_apply_zero`,
  `TauCeti.ModularGroup.mul_S_apply_apply_one`, `TauCeti.ModularGroup.neg_mul_S_apply_apply_zero`,
  `TauCeti.ModularGroup.neg_mul_S_apply_apply_one`: the columns of `γ Tⁿ`, `γ S` and `-(γ S)` in
  terms of those of `γ`.
* `Matrix.SpecialLinearGroup.coe_mul_T_zpow`, `Matrix.SpecialLinearGroup.coe_mul_S`: explicit
  `2 × 2` matrices of `γ * T ^ n` and `γ * S` for `γ ∈ SL₂(ℤ)`.
-/

public section

open Matrix
open scoped MatrixGroups

namespace Matrix.SpecialLinearGroup

/-- Multiplying `γ ∈ SL₂(ℤ)` on the right by `Tⁿ` adds `n` times the first column to the second. -/
theorem coe_mul_T_zpow (γ : SL(2, ℤ)) (n : ℤ) :
    (↑(γ * ModularGroup.T ^ n) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![γ 0 0, γ 0 0 * n + γ 0 1; γ 1 0, γ 1 0 * n + γ 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow, Matrix.mul_apply,
      Fin.sum_univ_two]

end Matrix.SpecialLinearGroup

namespace TauCeti.Matrix.SpecialLinearGroup

universe u

end TauCeti.Matrix.SpecialLinearGroup

namespace TauCeti.ModularGroup

open _root_.ModularGroup

/-- The first column of `γ Tⁿ` is that of `γ`. -/
theorem mul_T_zpow_apply_apply_zero (γ : SL(2, ℤ)) (n : ℤ) (i : Fin 2) :
    (γ * T ^ n) i 0 = γ i 0 := by
  simp [Matrix.SpecialLinearGroup.coe_mul, coe_T_zpow, Matrix.mul_apply, Fin.sum_univ_two]

/-- The second column of `γ Tⁿ` is `n` times the first column of `γ` plus its second column. -/
theorem mul_T_zpow_apply_apply_one (γ : SL(2, ℤ)) (n : ℤ) (i : Fin 2) :
    (γ * T ^ n) i 1 = γ i 0 * n + γ i 1 := by
  simp [Matrix.SpecialLinearGroup.coe_mul, coe_T_zpow, Matrix.mul_apply, Fin.sum_univ_two]

/-- The first column of `γ S` is the second column of `γ`. -/
theorem mul_S_apply_apply_zero (γ : SL(2, ℤ)) (i : Fin 2) : (γ * S) i 0 = γ i 1 := by
  simp [Matrix.SpecialLinearGroup.coe_mul, coe_S, Matrix.mul_apply, Fin.sum_univ_two]

/-- The second column of `γ S` is minus the first column of `γ`. -/
theorem mul_S_apply_apply_one (γ : SL(2, ℤ)) (i : Fin 2) : (γ * S) i 1 = -γ i 0 := by
  simp [Matrix.SpecialLinearGroup.coe_mul, coe_S, Matrix.mul_apply, Fin.sum_univ_two]

/-- The first column of `-(γ S)` is minus the second column of `γ`. -/
theorem neg_mul_S_apply_apply_zero (γ : SL(2, ℤ)) (i : Fin 2) : (-(γ * S)) i 0 = -γ i 1 := by
  rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, mul_S_apply_apply_zero]

/-- The second column of `-(γ S)` is the first column of `γ`. -/
theorem neg_mul_S_apply_apply_one (γ : SL(2, ℤ)) (i : Fin 2) : (-(γ * S)) i 1 = γ i 0 := by
  rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, mul_S_apply_apply_one, neg_neg]

end TauCeti.ModularGroup
