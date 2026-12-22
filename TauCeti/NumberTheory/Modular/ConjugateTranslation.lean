/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
public import Backport.Patch.Mathlib.FieldTheory.IntermediateField.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic


/-!
For `γ = [a,b;c,d]` in `SL₂(ℤ)`, the conjugate `γ Tʲ γ⁻¹` depends only on the first
column `(a,c)`. Its lower-left entry is `-j c²`. This calculation describes the
translations fixing the rational cusp `γ ∞` and turns congruence-subgroup membership
into a divisibility condition on the translation exponent. An element of `SL₂(ℤ)` with
vanishing lower-left entry, that is one fixing `∞` itself, is a signed translation `±Tʲ`,
and so commutes with every translation.

In `PSL(2, ℤ)`, distinct integer powers of `T` are pairwise non-conjugate
(`TauCeti.ModularGroup.eq_of_conj_coe_T_zpow_eq`), containment of a conjugate of `⟨T ^ a⟩` in
`⟨T ^ b⟩` forces `b ∣ a` (`TauCeti.ModularGroup.dvd_of_conj_zpowers_coe_T_zpow_le`), and every
cyclic translation subgroup `⟨T ^ k⟩` has infinite index
(`TauCeti.ModularGroup.index_zpowers_coe_T_zpow`).

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, §2.4.
-/

public section

open Matrix
open scoped MatrixGroups Pointwise

namespace TauCeti

/-- An element of `SL₂(ℤ)` with vanishing lower-left entry fixes the cusp `∞`, so it is a
translation up to sign: `Tᵇ` when its diagonal entries are `1`, and `-T⁻ᵇ` when they are `-1`,
where `b` is its upper-right entry. Adapted from the proof of
`ModularGroup.exists_eq_T_zpow_of_c_eq_zero` in Mathlib. -/
theorem ModularGroup.eq_T_zpow_or_eq_neg_T_zpow_of_c_eq_zero {g : SL(2, ℤ)}
    (hc : g 1 0 = 0) :
    g = ModularGroup.T ^ g 0 1 ∨ g = -ModularGroup.T ^ (-g 0 1) := by
  have had : g 0 0 * g 1 1 = 1 := by
    simpa only [det_fin_two, hc, mul_zero, sub_zero] using g.det_coe
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' had with ⟨ha, hd⟩ | ⟨ha, hd⟩
  · left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, hc, hd, ModularGroup.coe_T_zpow]
  · right
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, hc, hd, ModularGroup.coe_T_zpow]

end TauCeti
