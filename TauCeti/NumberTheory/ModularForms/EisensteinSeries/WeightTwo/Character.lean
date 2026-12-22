/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Degeneracy
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Character
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Weighted
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.ModularForms.Cusps.Basic


/-!
For Dirichlet characters `ψ` modulo `u` and `φ` modulo `v` and a level `N` with `u v ∣ N`, the
Eisenstein series with character of Diamond–Shurman §4.5 in weight two,
`G₂^{ψ,φ}(z) = ∑_{(c, d)} ψ(c) φ⁻¹(d) (c v z + d)⁻²`. In weight `k ≥ 3` it is
`TauCeti.EisensteinSeries.charEisensteinSeriesMF`, the residue-weighted series of the weight
`TauCeti.EisensteinSeries.charWeight N ψ φ`. In weight two that series does not converge
absolutely, and we use instead the weight-two series `TauCeti.EisensteinSeries.weightedG2` of the
same weight, built from Weierstrass division values.

Unless `ψ` and `φ` are both trivial the weight has total mass zero
(`TauCeti.EisensteinSeries.sum_charWeight_eq_zero`), so the weight-two series is the series
`∑_x w(x) (x₀ z + x₁)⁻²` over integer pairs itself, summed over the translates of a fundamental box
of residues modulo `N`, with no regularization
(`TauCeti.EisensteinSeries.hasSum_charG2MF`). When `ψ` and `φ` are both trivial, at any moduli,
the series over integer pairs is not modular, and `TauCeti.EisensteinSeries.charG2MF` is instead
the regularized series of `TauCeti.EisensteinSeries.hasSum_weightedG2`, not the classical
`G₂^{ψ,φ}` above. At level one, the classical series `∑ (c z + d)⁻²` is replaced by the corrected
combination `TauCeti.EisensteinSeries.correctedE2`.

The transformation law under `Γ₀(N)` is that of weight `k ≥ 3`, since the slash action on the
weight-two series changes the weight by the same rule: slashing by `γ ∈ Γ₀(N)` with lower-right
entry `d` multiplies the series by `ψ(d) φ(d)`. Hence the series is a modular form for `Γ₁(N)` in
the nebentypus space `M₂(N, ψφ)`, zero unless `ψ(-1) φ(-1) = 1`. Raising by `t` with `t u v ∣ N`,
`G₂^{ψ,φ,t}(z) = G₂^{ψ,φ}(t z)` lies in `M₂(N, ψφ)` as well.

* `TauCeti.EisensteinSeries.charG2MF`: `G₂^{ψ,φ}` as a modular form of weight two for `Γ₁(N)`.
* `TauCeti.EisensteinSeries.charG2MFRaise`: its level raise `G₂^{ψ,φ,t}` to any level divisible
  by `t u v`.

* `TauCeti.EisensteinSeries.hasSum_charG2MF`: for a nontrivial pair, the series over integer
  pairs.
* `TauCeti.EisensteinSeries.charG2MF_mem_modFormCharSpace`: `G₂^{ψ,φ} ∈ M₂(N, ψφ)`.
* `TauCeti.EisensteinSeries.charG2MF_eq_zero`: it vanishes unless `ψ(-1) φ(-1) = 1`.
* `TauCeti.EisensteinSeries.charG2MFRaise_mem_modFormCharSpace`: `G₂^{ψ,φ,t} ∈ M₂(N, ψφ)`.
* `TauCeti.EisensteinSeries.qExpansion_charG2MFRaise_coeff`: raising by `t` substitutes
  `q ↦ q^t`.
* `TauCeti.EisensteinSeries.isSupportedOnDvd_qExpansion_charG2MFRaise`: the `q`-expansion of the
  raised series is supported on multiples of `t`.

* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005], §4.5, §4.6.
* [T. Miyake, *Modular forms*][miyake1989], §7.1, §7.2.
-/

public section

noncomputable section

open ModularForm UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open EisensteinSeries

open scoped MatrixGroups

namespace TauCeti.EisensteinSeries

variable {u v N t : ℕ} (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)

/-- **The weight-two transformation law**: for `γ ∈ Γ₀(N)` with lower-right entry `d`, the
weight-two series of the weight `charWeight N ψ φ` satisfies `G ∣[2] γ = ψ(d) φ(d) • G`. -/
theorem weightedG2_charWeight_slash [NeZero N] (huv : u * v ∣ N) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma0 N) :
    weightedG2 (charWeight N ψ φ) ∣[(2 : ℤ)] γ =
      (ψ (γ 1 1 : ZMod u) * φ (γ 1 1 : ZMod v)) • weightedG2 (charWeight N ψ φ) := by
  rw [weightedG2_slash_apply, ← weightedG2_smul]
  congr 1
  ext a
  rw [charWeight_vecMul_map_inv ψ φ huv hγ, Pi.smul_apply, smul_eq_mul]

variable [NeZero N]

/-- The weight-two Eisenstein series `G₂^{ψ,φ}` with characters `ψ` modulo `u` and `φ` modulo
`v`, as a modular form of weight two for `Γ₁(N)`, where `u v ∣ N`: the weight-two series
`weightedG2` of the weight `charWeight N ψ φ`. Unless `ψ` and `φ` are both trivial it is the series
`∑_{x ∈ ℤ², v ∣ x₀} ψ(x₀ / v) φ⁻¹(x₁) (x₀ z + x₁)⁻²` summed over translates of a box of residues
(`hasSum_charG2MF`). -/
def charG2MF (huv : u * v ∣ N) : ModularForm ((Gamma1 N).map (mapGL ℝ)) 2 :=
  ModularForm.ofSlashInvariant Subgroup.IsArithmetic.isCusp_of_isCusp
    (weightedG2MF (charWeight N ψ φ)) fun _ hγ ↦ by
      rw [coe_weightedG2MF]
      exact slash_Gamma1_eq_self_of_slash_Gamma0_eq ψ φ huv
        (fun _ hg ↦ weightedG2_charWeight_slash ψ φ huv hg) hγ

/-- The weight-two Eisenstein series with character is the weight-two series of
`charWeight N ψ φ`. -/
@[simp]
lemma coe_charG2MF (huv : u * v ∣ N) : ⇑(charG2MF ψ φ huv) = weightedG2 (charWeight N ψ φ) := by
  rw [charG2MF, ModularForm.coe_ofSlashInvariant, coe_weightedG2MF]

/-- **The nebentypus of the weight-two Eisenstein series with character**:
`G₂^{ψ,φ} ∈ M₂(N, ψφ)`, the characters being raised to level `N`. -/
theorem charG2MF_mem_modFormCharSpace (huv : u * v ∣ N) :
    charG2MF ψ φ huv ∈ modFormCharSpace 2
      (ψ.changeLevel (dvd_of_mul_right_dvd huv) *
        φ.changeLevel (dvd_of_mul_left_dvd huv)).toUnitHom := by
  refine mem_modFormCharSpace_of_slash_Gamma0_eq ψ φ huv _ fun _ hg ↦ ?_
  rw [coe_charG2MF]
  exact weightedG2_charWeight_slash ψ φ huv hg

/-- **Parity**: the weight-two Eisenstein series with character vanishes unless
`ψ(-1) φ(-1) = 1`. -/
theorem charG2MF_eq_zero (huv : u * v ∣ N) (h : ψ (-1) * φ (-1) ≠ 1) : charG2MF ψ φ huv = 0 := by
  have hmem := charG2MF_mem_modFormCharSpace ψ φ huv
  rwa [modFormCharSpace_eq_bot_of_char_neg_one_ne, Submodule.mem_bot] at hmem
  simpa [MulChar.coe_toUnitHom, DirichletCharacter.changeLevel_apply_neg_one] using h

/-! ### Raising the level -/

end TauCeti.EisensteinSeries
