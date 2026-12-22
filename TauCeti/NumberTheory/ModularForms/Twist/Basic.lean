/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.NumberTheory.ModularForms.NormTrace
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import TauCeti.NumberTheory.ModularForms.DiamondOperators
import Mathlib.Data.ZMod.Units
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
public import Backport.Patch.Mathlib.Algebra.Order.Group.Cyclic
public import Backport.Patch.Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Endomorphism
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Backport.Patch.Mathlib.Data.Nat.Squarefree
public import Backport.Patch.Mathlib.NumberTheory.DirichletCharacter.Basic
public import Backport.Patch.Mathlib.NumberTheory.ModularForms.NormTrace
public import Backport.Patch.Mathlib.RingTheory.FractionalIdeal.Basic
public import Backport.Patch.Mathlib.RingTheory.Int.Basic
public import Backport.Patch.Mathlib.RingTheory.Trace.Basic
public import Backport.Patch.Mathlib.RingTheory.Valuation.ValuativeRel.Basic


/-!
For `Φ : ZMod M → ℂ` and a modular form `f` for `Γ₁(N)` with `q`-expansion `∑ aₙ qⁿ`, the
*twist* `f ⊗ Φ` is the modular form with `q`-expansion `∑ Φ(n) aₙ qⁿ`. It is the finite
combination of translates

`(f ⊗ Φ)(τ) = M⁻¹ ∑_{a mod M} 𝓕Φ(a) f(τ + a / M)`,

where `𝓕Φ` is the discrete Fourier transform of `Φ` on `ZMod M` (`ZMod.dft`): translating by
`a / M` multiplies the `n`-th coefficient by the root of unity `e(an / M)`, and Fourier inversion
on `ZMod M` turns the resulting combination of roots of unity back into `Φ(n)`.

Each translate `f(τ + a / M)` is a form for the conjugate of `Γ₁(N)` by `[1, a/M; 0, 1]`, and
that conjugate contains `Γ₁(L)` as soon as `N M ∣ L` and `M² ∣ L`. So `f ⊗ Φ` is a modular form
of level `Γ₁(L)`, and a cusp form when `f` is one; holomorphy and the conditions at the cusps come
from mathlib's `ModularForm.translate` and `CuspForm.translate`. The least such `L` is
`M · lcm(N, M)`. This is the level the matrix computation below produces, not the sharp level of
Atkin–Li.

When `Φ = ψ` is a Dirichlet character modulo `M` and `f ∈ M_k(Γ₁(N), χ)`, the twist lies in
`M_k(Γ₁(L), χψ²)`. Moving `[1, a/M; 0, 1]` past a matrix `γ ∈ Γ₀(L)` with lower-right entry `d`
gives a matrix of `Γ₀(N)` whose lower-right entry is still `d` modulo `N`, followed by the
translation by `a d² / M`. Reindexing `a ↦ a d²` then multiplies `𝓕ψ` by `ψ(d)²`. No primitivity
of `ψ` is needed. For primitive `ψ`, `𝓕ψ` is a Gauss-sum multiple of `ψ⁻¹`
(`DirichletCharacter.IsPrimitive.fourierTransform_eq_inv_mul_gaussSum`), and the formula above
becomes the classical expression of the twist through Gauss sums.

* `ModularForm.twist`, `CuspForm.twist`: the twist `f ⊗ Φ`, from level `Γ₁(N)`
  to level `Γ₁(L)` for `N * M ∣ L` and `M * M ∣ L`, with their `ℂ`-linear packagings
  `twistₗ`.

* `TauCeti.exists_upperRightHom_mul_mapGL_eq_mapGL_mul_upperRightHom`: moving the translation
  `[1, a/M; 0, 1]` past `γ ∈ SL(2, ℤ)` with `M² ∣ γ₁₀` yields `γ' [1, a'/M; 0, 1]` for an integral
  `γ'` and any `a' ≡ a d² (mod M)`.
* `TauCeti.Gamma1_map_le_conjAct_upperRightHom`: `Γ₁(L) ≤ [1, a/M; 0, 1]⁻¹ Γ₁(N) [1, a/M; 0, 1]`.
* `ModularForm.twist_apply`: `(f ⊗ Φ)(τ) = M⁻¹ ∑ₐ 𝓕Φ(a) f(τ + a / M)`.
* `ModularForm.twist_coe_cuspForm`: twisting commutes with the inclusion of cusp forms into
  modular forms.
* `ModularForm.qExpansion_twist_coeff`, `CuspForm.qExpansion_twist_coeff`:
  `aₙ(f ⊗ Φ) = Φ(n) aₙ(f)`.
* `ModularForm.twist_mem_modFormCharSpace`,
  `CuspForm.twist_mem_cuspFormCharSpace`: the twist of `f ∈ M_k(Γ₁(N), χ)` by a
  Dirichlet character `ψ` modulo `M` lies in `M_k(Γ₁(L), χψ²)`, and likewise for `S_k`.

* G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, Proposition 3.64.
* A. O. L. Atkin, W.-C. W. Li, *Twists of newforms and pseudo-eigenvalues of `W`-operators*,
  Invent. Math. 48 (1978), for the sharper level of the twist.
-/

public noncomputable section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup ZMod
open Matrix.GeneralLinearGroup (upperRightHom)

open scoped MatrixGroups ModularForm Pointwise

namespace TauCeti

variable {M N L : ℕ} {k : ℤ}

/-- **Moving a translation by `a / M` past a matrix of `Γ₀(M²)`.** Let `γ = [A, B; C, D]` be in
`SL(2, ℤ)` with `C = M² c`, and let `a' ≡ a D² (mod M)`. Then
`[1, a/M; 0, 1] γ = γ' [1, a'/M; 0, 1]` for some `γ' ∈ SL(2, ℤ)` with lower-left entry `C`,
upper-left entry `A + a M c` and lower-right entry `D - a' M c`.

The congruence on `a'` is what makes `γ'` integral: `A D ≡ 1 (mod M)`, so `a D ≡ a' A (mod M)`.
For `M = 0` both translations are the identity (`a / 0 = 0`) and `γ' = γ`. -/
theorem exists_upperRightHom_mul_mapGL_eq_mapGL_mul_upperRightHom (γ : SL(2, ℤ))
    {c a a' : ℤ} (hc : γ 1 0 = M * M * c) (ha : (a' : ZMod M) = a * (γ 1 1 : ZMod M) ^ 2) :
    ∃ γ' : SL(2, ℤ), γ' 0 0 = γ 0 0 + a * M * c ∧ γ' 1 0 = γ 1 0 ∧
      γ' 1 1 = γ 1 1 - a' * M * c ∧
      upperRightHom ((a : ℝ) / M) * mapGL ℝ γ = mapGL ℝ γ' * upperRightHom ((a' : ℝ) / M) := by
  rcases eq_or_ne M 0 with rfl | hM0
  · exact ⟨γ, by simp, rfl, by simp, by simp⟩
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have h := γ.det_coe
    rwa [Matrix.det_fin_two] at h
  -- `a D ≡ a' A (mod M)`, because `A D ≡ 1 (mod M)`
  obtain ⟨e, he⟩ : (M : ℤ) ∣ a * γ 1 1 - a' * γ 0 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hAD : (γ 0 0 : ZMod M) * γ 1 1 = 1 := by
      have := congrArg (Int.cast : ℤ → ZMod M) hdet
      push_cast [hc, ZMod.natCast_self] at this
      simpa using this
    push_cast
    rw [ha]
    linear_combination (-(a : ZMod M) * γ 1 1) * hAD
  let γ' : SL(2, ℤ) :=
    ⟨!![γ 0 0 + a * M * c, γ 0 1 + e - a * a' * c; γ 1 0, γ 1 1 - a' * M * c], by
      rw [Matrix.det_fin_two_of]
      linear_combination hdet + (M * c) * he + (a * a' * c - e) * hc⟩
  have hγ' : (γ' : Matrix (Fin 2) (Fin 2) ℤ) =
      !![γ 0 0 + a * M * c, γ 0 1 + e - a * a' * c; γ 1 0, γ 1 1 - a' * M * c] :=
    rfl
  refine ⟨γ', by simp [hγ'], by simp [hγ'], by simp [hγ'], ?_⟩
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM0
  have hcR : (γ 1 0 : ℝ) = M * M * c := by exact_mod_cast hc
  have heR : (a : ℝ) * γ 1 1 - a' * γ 0 0 = M * e := by exact_mod_cast he
  -- the `(0, 0)` and `(1, 0)` entries close by `simp`; the `(0, 1)` entry is `a D ≡ a' A`
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, mapGL_coe_matrix, hγ', hcR] <;>
    field_simp
  · linear_combination heR
  · ring

/-- **The level of a translate by `a / M`.** For `N * M ∣ L` and `M * M ∣ L`, `Γ₁(L)` is contained
in the conjugate `[1, a/M; 0, 1]⁻¹ Γ₁(N) [1, a/M; 0, 1]`, so the translate `τ ↦ f(τ + a/M)` of a
form for `Γ₁(N)` is a form for `Γ₁(L)`. -/
theorem Gamma1_map_le_conjAct_upperRightHom (hNL : N * M ∣ L) (hML : M * M ∣ L)
    (a : ℤ) : (Gamma1 L).map (mapGL ℝ) ≤
      ConjAct.toConjAct (upperRightHom ((a : ℝ) / M))⁻¹ • (Gamma1 N).map (mapGL ℝ) := by
  rintro _ ⟨γ, hγ, rfl⟩
  rw [map_inv, Subgroup.mem_inv_pointwise_smul_iff, ConjAct.toConjAct_smul]
  obtain ⟨hA, hD, hC⟩ := (Gamma1_mem L γ).mp hγ
  obtain ⟨c, hc, hNc⟩ := CongruenceSubgroup.exists_eq_mul_mul_of_mem_Gamma0 hNL hML
    (Gamma1_in_Gamma0 L hγ)
  have hDM : ((γ 1 1 : ℤ) : ZMod M) = 1 := by
    simpa [map_one] using congrArg (ZMod.castHom (dvd_of_mul_left_dvd hML) (ZMod M)) hD
  obtain ⟨γ', hA', hC', hD', heq⟩ :=
    exists_upperRightHom_mul_mapGL_eq_mapGL_mul_upperRightHom γ (a := a) (a' := a) hc
      (by rw [hDM]; ring)
  refine ⟨γ', ?_, by rw [heq, mul_inv_cancel_right]⟩
  have hN : ((a * M * c : ℤ) : ZMod N) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by rw [mul_assoc]; exact hNc.mul_left a)
  have hNL' : N ∣ L := dvd_of_mul_right_dvd hNL
  rw [SetLike.mem_coe, Gamma1_mem, hA', hC', hD', Int.cast_add, Int.cast_sub, hN, add_zero,
    sub_zero]
  exact ⟨by simpa [map_one] using congrArg (ZMod.castHom hNL' (ZMod N)) hA,
    by simpa [map_one] using congrArg (ZMod.castHom hNL' (ZMod N)) hD,
    by simpa using congrArg (ZMod.castHom hNL' (ZMod N)) hC⟩

/-- **The twist of a modular form by a function modulo `M`.** For `Φ : ZMod M → ℂ` and a modular
form `f` for `Γ₁(N)`, the modular form `f ⊗ Φ` for `Γ₁(L)`, where `N * M ∣ L` and `M * M ∣ L`,
given by `(f ⊗ Φ)(τ) = M⁻¹ ∑_{a mod M} 𝓕Φ(a) f(τ + a / M)` (`twist_apply`). Its `q`-expansion is
`∑ Φ(n) aₙ(f) qⁿ` (`qExpansion_twist_coeff`). -/
def _root_.ModularForm.twist [NeZero M] (Φ : ZMod M → ℂ) (hNL : N * M ∣ L) (hML : M * M ∣ L)
    (f : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    _root_.ModularForm ((Gamma1 L).map (mapGL ℝ)) k :=
  (M : ℂ)⁻¹ • ∑ a : ZMod M, 𝓕 Φ a •
    _root_.ModularForm.restrict (Gamma1_map_le_conjAct_upperRightHom hNL hML (a.val : ℤ))
      (_root_.ModularForm.translate f (upperRightHom (((a.val : ℤ) : ℝ) / M)))

/-- The defining formula of the twist: `(f ⊗ Φ)(τ) = M⁻¹ ∑ₐ 𝓕Φ(a) f(τ + a / M)`. -/
@[simp]
lemma _root_.ModularForm.twist_apply [NeZero M] (Φ : ZMod M → ℂ) (hNL : N * M ∣ L)
    (hML : M * M ∣ L)
    (f : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) k) (τ : ℍ) :
    ModularForm.twist Φ hNL hML f τ =
      (M : ℂ)⁻¹ * ∑ a : ZMod M, 𝓕 Φ a * f (((a.val : ℝ) / M) +ᵥ τ) := by
  simp only [ModularForm.twist, FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply,
    Finset.sum_apply,
    smul_eq_mul,
    _root_.ModularForm.coe_restrict, _root_.ModularForm.coe_translate,
    ModularForm.slash_upperRightHom_apply, Int.cast_natCast]

/-- **The twist of a cusp form by a function modulo `M`.** For `Φ : ZMod M → ℂ` and a cusp form
`f` for `Γ₁(N)`, the cusp form `f ⊗ Φ` for `Γ₁(L)`, where `N * M ∣ L` and `M * M ∣ L`, given by
`(f ⊗ Φ)(τ) = M⁻¹ ∑_{a mod M} 𝓕Φ(a) f(τ + a / M)`. Its underlying function is that of the twist
of `f` as a modular form (`coe_twist`). -/
def _root_.CuspForm.twist [NeZero M] (Φ : ZMod M → ℂ) (hNL : N * M ∣ L) (hML : M * M ∣ L)
    (f : _root_.CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    _root_.CuspForm ((Gamma1 L).map (mapGL ℝ)) k :=
  (M : ℂ)⁻¹ • ∑ a : ZMod M, 𝓕 Φ a •
    _root_.CuspForm.restrict (Gamma1_map_le_conjAct_upperRightHom hNL hML (a.val : ℤ))
      (_root_.CuspForm.translate f (upperRightHom (((a.val : ℤ) : ℝ) / M)))

/-- The defining formula of the twist of a cusp form: `(f ⊗ Φ)(τ) = M⁻¹ ∑ₐ 𝓕Φ(a) f(τ + a / M)`. -/
@[simp]
lemma _root_.CuspForm.twist_apply [NeZero M] (Φ : ZMod M → ℂ) (hNL : N * M ∣ L)
    (hML : M * M ∣ L)
    (f : _root_.CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (τ : ℍ) :
    CuspForm.twist Φ hNL hML f τ =
      (M : ℂ)⁻¹ * ∑ a : ZMod M, 𝓕 Φ a * f (((a.val : ℝ) / M) +ᵥ τ) := by
  have htr (x : ℝ) : ⇑(_root_.CuspForm.translate f (upperRightHom x)) =
      ⇑f ∣[k] (upperRightHom x : GL (Fin 2) ℝ) := rfl
  simp only [CuspForm.twist, FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply,
    Finset.sum_apply,
    smul_eq_mul, _root_.CuspForm.coe_restrict, htr,
    ModularForm.slash_upperRightHom_apply, Int.cast_natCast]

/-- The twist of a cusp form has the same underlying function as the twist of `f` regarded as a
modular form. -/
@[simp]
lemma _root_.CuspForm.coe_twist [NeZero M] (Φ : ZMod M → ℂ) (hNL : N * M ∣ L)
    (hML : M * M ∣ L)
    (f : _root_.CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    ⇑(CuspForm.twist Φ hNL hML f) =
      ⇑(ModularForm.twist Φ hNL hML (f : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) k)) := by
  ext τ
  simp

section QExpansion

/-- **The `q`-expansion of a twist.** `aₙ(f ⊗ Φ) = Φ(n) aₙ(f)` for every `n`. -/
@[simp]
theorem _root_.ModularForm.qExpansion_twist_coeff [NeZero M] (Φ : ZMod M → ℂ)
    (hNL : N * M ∣ L)
    (hML : M * M ∣ L) (f : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) k) (n : ℕ) :
    (qExpansion 1 (ModularForm.twist Φ hNL hML f)).coeff n =
      Φ n * (qExpansion 1 f).coeff n := by
  have : Fact (IsCusp OnePoint.infty ((Gamma1 N).map (mapGL ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos (one_mem_strictPeriods_Gamma1_map N)⟩
  -- Fourier inversion on `ZMod M` expresses `Φ` through the additive characters
  have hinv (m : ZMod M) : Φ m = (M : ℂ)⁻¹ * ∑ a, 𝓕 Φ a * stdAddChar (a * m) := by
    conv_lhs => rw [← LinearEquiv.symm_apply_apply dft Φ]
    simp [ZMod.invDFT_apply, mul_comm]
  -- translating by `a / M` multiplies `q ^ m` by the root of unity `e(a m / M)`
  have hq (a : ZMod M) (m : ℕ) (τ : ℍ) :
      Function.Periodic.qParam 1 ((((a.val : ℝ) / M) +ᵥ τ : ℍ) : ℂ) ^ m =
        stdAddChar (a * (m : ZMod M)) * Function.Periodic.qParam 1 (τ : ℂ) ^ m := by
    have ham : a * (m : ZMod M) = ((a.val * m : ℕ) : ℤ) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
    have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
    rw [ham, ZMod.stdAddChar_coe, coe_vadd, Function.Periodic.qParam,
      Function.Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
  have key : ∀ τ : ℍ, HasSum (fun m : ℕ ↦ (Φ m * (qExpansion 1 f).coeff m) •
      Function.Periodic.qParam 1 (τ : ℂ) ^ m) (ModularForm.twist Φ hNL hML f τ) := by
    intro τ
    rw [ModularForm.twist_apply]
    refine ((hasSum_sum fun a _ ↦ (_root_.ModularForm.hasSum_qExpansion f one_pos
      (one_mem_strictPeriods_Gamma1_map N) (((a.val : ℝ) / M) +ᵥ τ)).mul_left (𝓕 Φ a)).mul_left
      (M : ℂ)⁻¹).congr_fun fun m ↦ ?_
    rw [hinv, smul_eq_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hq]
    ring
  exact (ModularFormClass.qExpansion_coeff_unique one_pos (one_mem_strictPeriods_Gamma1_map L)
    key n).symm

/-- **The `q`-expansion of a twisted cusp form.** `aₙ(f ⊗ Φ) = Φ(n) aₙ(f)` for every `n`. -/
theorem _root_.CuspForm.qExpansion_twist_coeff [NeZero M] (Φ : ZMod M → ℂ)
    (hNL : N * M ∣ L)
    (hML : M * M ∣ L) (f : _root_.CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (n : ℕ) :
    (qExpansion 1 (CuspForm.twist Φ hNL hML f)).coeff n =
      Φ n * (qExpansion 1 f).coeff n := by
  rw [CuspForm.coe_twist]
  exact ModularForm.qExpansion_twist_coeff Φ hNL hML _ n

end QExpansion

section Nebentypus

end Nebentypus

end TauCeti
