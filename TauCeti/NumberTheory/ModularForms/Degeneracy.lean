/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Data.ZMod.Divisibility
import TauCeti.Data.ZMod.Units
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.RingTheory.Radical.NatInt
public import TauCeti.Algebra.GroupWithZero.Divisibility
public import TauCeti.NumberTheory.ModularForms.Basic
public import Mathlib.Data.ZMod.Units
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
public import TauCeti.NumberTheory.ModularForms.Degeneracy.ConjScale
public import TauCeti.NumberTheory.ModularForms.DiamondOperators
public import TauCeti.NumberTheory.HeckeRing.GLn.Diagonal.Basic
public import Mathlib.RingTheory.PowerSeries.Expand
import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.Data.Finset.Finsupp
import Mathlib.Data.PNat.Defs
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import Mathlib.RingTheory.PowerSeries.Basic
public import Backport.Patch.Mathlib.Data.Nat.Squarefree
public import Backport.Patch.Mathlib.NumberTheory.ModularForms.QExpansion
public import Backport.Patch.Mathlib.RingTheory.Valuation.Basic


/-!
For a positive integer `d`, the *level-raising* (or *degeneracy*) map `V_d` sends a function on
the upper half-plane to `τ ↦ f (d τ)`. It is the slash action by `diag(d, 1)`, renormalized by
`d ^ (1 - k)` so that no power of `d` is introduced.

Properties of `f` transport **up** to `V_d f` — the level of the congruence subgroup, the
eigenvalue and nebentypus transport, the `q`-expansion — which is what makes `V_d` a map of
modular forms. Two of them also read back **down**: the slash transformation law
(`slash_conjScale_eq_smul_of_slash_scaleGL`) and holomorphy
(`mdifferentiable_of_comp_scaleGL_smul`), which, together with boundedness at the cusps (supplied
separately), is what recognizes a bare function as a form at the lower level. The `q`-expansion
results go up only.

* `TauCeti.scaleGL d`: the diagonal element `!![d, 0; 0, 1]` of `GL(2, ℝ)`, a value of
  `TauCeti.diagGL` (from `TauCeti.NumberTheory.ModularForms.Degeneracy.ConjScale`).
* `TauCeti.conjScale`: the entry rearrangement `(a, b; d c, e) ↦ (a, d b; c, e)` on an integral
  matrix whose lower-left entry is `d * c`, realizing conjugation by `diag(d, 1)` when `d ≠ 0`
  (from `Degeneracy.ConjScale`).
* `TauCeti.conjInvScale`: the entry rearrangement `(a, d b; c, e) ↦ (a, b; d c, e)` on an
  integral matrix whose upper-right entry is `d * b`, realizing conjugation by `diag(d, 1)⁻¹`
  (and mutually inverse to `conjScale`) when `d ≠ 0`, and undone by `conjScale 0` at `d = 0` when
  the discarded lower-left entry is resupplied (from `Degeneracy.ConjScale`).
* `TauCeti.conjScaleGamma0 hδ`: for `δ ∣ N`, the homomorphism `Γ₀(N) →* SL(2, ℤ)` sending
  `(a, b; c, e)` to `(a, δ b; c / δ, e)`, the conjugation by `diag(δ, 1)` when `δ ≠ 0`; it fixes
  `-1` and sends `Tⁿ` to `T^{δ n}` (`TauCeti.conjScaleGamma0_negOne`,
  `TauCeti.conjScaleGamma0_T_zpow`, from `Degeneracy.ConjScale`).
* `TauCeti.gamma1Conj q N`: the intersection of `SL(2, ℤ)` with the conjugate
  `diag(q, 1) Γ₁(N) diag(q, 1)⁻¹`, a subgroup of `SL(2, ℤ)` of finite index for `N ≠ 0`; it is the
  whole conjugate when `q ∣ N`.
* `TauCeti.ModularForm.levelRaise`, `TauCeti.CuspForm.levelRaise`: the operator `V_d`, taking a
  form for `𝒢` to a form for any group `𝒢'` conjugated into `𝒢` by `diag(d, 1)`, together with
  their `ℂ`-linear packagings `levelRaiseₗ`.

* `TauCeti.map_natDiagGL_d_one_eq_scaleGL`: the rational matrix `diag(d, 1)`,
  `HeckeRing.GLn.natDiagGL 2 ![d, 1]`, pushes forward to `scaleGL d`.
* `TauCeti.ModularForm.levelRaise_apply`: `(V_d f) τ = f (d τ)`, the defining formula from which
  the algebraic properties (`levelRaise_one_apply`, `ModularForm.levelRaise_one`,
  `levelRaise_levelRaise`, `levelRaise_injective`, `finrank_map_levelRaiseₗ`) all follow.
* `TauCeti.slash_mapGL_eq_smul_of_unitsMap_eq`: a `T`-periodic function whose level-raise carries a
  nebentypus trivial on the kernel of `(ZMod N)ˣ → (ZMod (N/l))ˣ` transforms under each
  `γ' ∈ Γ₀(N / l)` by the character value at any unit lying over the label of `γ'`.
* `TauCeti.slash_mapGL_eq_self_of_mem_Gamma1_div`: the trivial-label case of the previous result —
  such a `T`-periodic function is invariant under all of `Γ₁(N / l)`.
* `TauCeti.Gamma1_map_le_conjAct_scaleGL`, `TauCeti.Gamma0_map_le_conjAct_scaleGL`: the level
  transport, `Γ₁(dM) ≤ diag(d,1)⁻¹ Γ₁(M) diag(d,1)` and likewise for `Γ₀`, which is what makes
  `V_d` a map `M_k(Γ₁(M)) → M_k(Γ₁(dM))`.
* `TauCeti.mem_gamma1Conj_iff`, `TauCeti.gamma1Conj_le_Gamma1`, `TauCeti.gamma1Conj_eq_inf`,
  `TauCeti.exists_mul_gamma1Conj_eq_of_mem_Gamma1`: the conjugate of `Γ₁(N)` by `diag(q, 1)`, its
  position below `Γ₁(M)` for `q * M ∣ N`, its intersection with `Γ₁(m)`, and the factorisation
  `Γ₁(gcd m K) ⊆ Γ₁(m) · diag(q, 1) Γ₁(K) diag(q, 1)⁻¹` for `rad q ∣ K`.
* `TauCeti.exists_eq_T_zpow_mul_conjScale_mul_T_zpow`: the `T`-factorisation, in the other
  direction. For `l ∣ N`, every `γ' ∈ Γ₀(N / l)` is `T ^ i * conjScale l γ c * T ^ j` for some
  `i, j, c : ℤ` and some `γ ∈ Γ₀(N)` whose lower-left entry factors as `γ 1 0 = l * c` — a level
  can be raised back from `N / l` to `N` at the cost of two translations — together with the
  bookkeeping `γ 1 1 = γ' 1 1 - γ' 1 0 * j` that pins the lower-right entry of `γ`, which is what
  a nebentypus of level `N` reads off it.
* `ModularForm.coe_levelRaise_slash_eq_smul`,
  `CuspForm.coe_levelRaise_slash_eq_smul`:
  the eigenvalue transport. Slashing `V_d f` by `γ` produces the same scalar that slashing `f`
  by the conjugate matrix `conjScale d γ` does.
* `ModularForm.diamondOp_levelRaise`, `TauCeti.CuspForm.diamondOpCusp_levelRaise`: `V_d`
  intertwines diamond operators between a divisor level and any multiple of the raised level.
* `TauCeti.slash_scaleGL_mem_functionCharSpace_of_dvd`,
  `TauCeti.ModularForm.levelRaise_mem_modFormCharSpace_of_dvd`,
  `TauCeti.CuspForm.levelRaise_mem_cuspFormCharSpace_of_dvd`: for `d * M ∣ N`, the slash by
  `diag(d, 1)` and `V_d` take nebentypus `χ` at level `M` to `χ ∘ ZMod.unitsMap` at level `N`.
* `TauCeti.ModularForm.restrict_mem_modFormCharSpace`,
  `TauCeti.CuspForm.restrict_mem_cuspFormCharSpace`: the same transport for the degeneracy map
  `V₁` at a divisor. Reading a form of level `M` as a form of level `N` for any `M ∣ N` carries
  `M_k(Γ₁(M), χ)` into `M_k(Γ₁(N), χ ∘ ZMod.unitsMap)`, and likewise for `S_k`. These are the
  `d = 1` case of the two theorems above, restated for Mathlib's restriction `restrict`; the
  restatement is exactly `ModularForm.levelRaise_one` and `CuspForm.levelRaise_one`, so no
  nebentypus argument is repeated for them.
* `TauCeti.slash_conjScale_eq_smul_of_slash_scaleGL`,
  `TauCeti.mdifferentiable_of_comp_scaleGL_smul`: the descent, for an `f : ℍ → ℂ` not assumed to
  be a form. If the level-raise of `f` is an eigenvector of the slash by `γ`, then `f` is one
  for `conjScale d γ` with the same eigenvalue, and if the level-raise of `f` is holomorphic
  then so is `f`. These are what read a transformation law and holomorphy back down from
  `V_d f` to `f`, as the level-lowering step of the conductor theorem does.
* `TauCeti.ModularForm.qExpansion_levelRaise`, `TauCeti.CuspForm.qExpansion_levelRaise`: the
  `q`-expansion of `V_d f` is that of `f` with `q` replaced by `q ^ d`, that is, its
  `PowerSeries.expand d`; on coefficients (`TauCeti.ModularForm.qExpansion_levelRaise_coeff`
  and `TauCeti.CuspForm.qExpansion_levelRaise_coeff`), `aₙ(V_d f) = a_{n/d}(f)` for `d ∣ n` and
  `0` otherwise.
* `ModularForm.isSupportedOnDvd_qExpansion_levelRaise`,
  `CuspForm.isSupportedOnDvd_qExpansion_levelRaise`: the same fact as a support statement — the
  `q`-expansion of `V_d f` is supported on the multiples of `d`. This is the forward half of the
  Atkin–Lehner description of the old subspace.
* `ModularForm.linearIndependent_levelRaise`, `CuspForm.linearIndependent_levelRaise`: when
  `[𝒢'.HasDetOne]` and `(1 : ℝ) ∈ 𝒢.strictPeriods`, the level-raises `V_{d i} f` in `M_k(𝒢')`
  (or `S_k(𝒢')`) at pairwise distinct positive indices `d i` of a modular form with a nonzero
  positive-degree `q`-expansion coefficient (in particular, of any nonzero cusp form) are
  `ℂ`-linearly independent.

The old subspace is spanned by the images of the `V_d`.

* Diamond–Shurman, *A first course in modular forms*, §5.6
* Miyake, *Modular forms*, §4.6
* The `T`-factorisation section is ported from the AINTLIB `LeanModularForms` project
  (Chris Birkbeck),
  [`HeckeRIngs/GL2/LevelRaise.lean`](https://github.com/CBirkbeck/AINTLIB), declarations
  `exists_T_levelRaiseConj_T_factor` (:491) and its supports
  `eq_T_zpow_mul_levelRaiseConj_mul_T_zpow` (:471), `primeProductCoprime` (:410),
  `dvd_primeProductCoprime_of_not_dvd` (:413), `not_dvd_primeProductCoprime_of_dvd` (:419),
  `exists_shift_isCoprime` (:430), `shiftJ` (:450), `shiftJ_spec` (:453) and
  `natCast_dvd_levelRaiseConj_lower_left` (:465), all Apache-2.0 at commit
  `2baa76f742bdb4fb8ee323fabba41203bd390e08`. The source's `levelRaiseConjOfDvd` (:98) is this
  file's `conjScale`, so the statement is phrased with `conjScale` and TauCeti's `Gamma0` API
  rather than porting a second conjugation; the source's `shiftJ`/`shiftJ_spec` pair is not
  ported at all, its Bézout step being TauCeti's existing `ZMod.exists_dvd_sub_val_mul`. The
  coprime shift `exists_shift_isCoprime` is `IsCoprime.exists_isCoprime_sub_mul` in
  `TauCeti/Data/ZMod/Units.lean`, proved there from `ZMod.exists_isCoprime_mul_intCast_eq`, so its
  prime-product supports are not ported.
* The descent section adapts [AINTLIB](https://github.com/CBirkbeck/AINTLIB) commit
  `2baa76f74`, Apache-2.0, Chris Birkbeck,
  `projects/LeanModularForms/LeanModularForms/Eigenforms/ConductorTheorem.lean` lines 84-137 —
  the level-lowering block of `conductor_theorem_dichotomy_cuspForm_strong`. Half of that block
  is deliberately not ported: `ModularGroup_T_mem_Gamma1`, `conductor_slash_levelRaise_eq` and
  `smul_levelRaiseFun` already exist here in more general form (`T_zpow_mem_Gamma1`,
  `ModularForm.coe_levelRaise_slash_eq_smul` with `mem_modFormCharSpace_iff_nebentypus`, and the
  `ℂ`-linearity of `levelRaiseₗ`), and AINTLIB's two `fun_eq_..._inv_smul` lemmas are not
  needed, mathlib's `mdifferentiable_smul` reaching the holomorphy descent directly.
* `ModularForm.isSupportedOnDvd_qExpansion_levelRaise` and its cusp-form counterpart are adapted
  from [AINTLIB](https://github.com/CBirkbeck/AINTLIB) commit `2baa76f74`, Apache-2.0,
  Chris Birkbeck, `projects/LeanModularForms/LeanModularForms/Eigenforms/AtkinLehner.lean`,
  where they are `qExpansion_modularFormLevelRaise_isSupportedOnDvd` and
  `qExpansion_levelRaise_isSupportedOnDvd`. They live here rather than beside the rest of that
  file's material because they are statements about `V_d`; the power-series predicate they
  conclude in is `PowerSeries.IsSupportedOnDvd`, adapted from the same source file into
  `TauCeti/RingTheory/PowerSeries/Support.lean`. Each proof is one rewrite by
  `qExpansion_levelRaise` and then `PowerSeries.isSupportedOnDvd_expand`, where the source
  recomputes coefficients.
-/

public noncomputable section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup Function

open scoped Manifold MatrixGroups ModularForm Pointwise

namespace TauCeti

variable {k : ℤ} {d : ℕ}

/-! ### The scaling matrix `diag(d, 1)` -/

/-- **`diag(d, 1)` over `ℚ`.** `scaleGL` is stated over `ℝ`, where the slash action lives, but
some arguments need the same matrix over `ℚ`: the cusp argument, because what makes
`diag(d, 1)⁻¹ · A` carry cusps to cusps is precisely that it is *rational*, and the Hecke
operators, where `HeckeRing.GLn.natDiagGL 2 ![d, 1]` (`HeckeRing.GL2.scaleRep d`) is the
rational scaling matrix in the diamond-twisted term of `T_p` for a prime `p` and in commuting
Hecke operators past `V_d`. That rational matrix maps to `scaleGL d`. -/
@[simp]
lemma map_natDiagGL_d_one_eq_scaleGL [NeZero d] :
    Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ) (HeckeRing.GLn.natDiagGL 2 ![d, 1]) =
      scaleGL d := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  apply Units.ext
  ext i j
  rw [Matrix.GeneralLinearGroup.map_apply, HeckeRing.GLn.natDiagGL_coe 2 ![d, 1]
    (fun i ↦ by fin_cases i <;> simp [hd]), coe_scaleGL]
  fin_cases i <;> fin_cases j <;> simp

/-- Slashing by `diag(d, 1)` rescales the argument and introduces the factor `d ^ (k - 1)`. -/
lemma slash_scaleGL_apply [NeZero d] (k : ℤ) (f : ℍ → ℂ) (τ : ℍ) :
    (f ∣[k] scaleGL d) τ = (d : ℂ) ^ (k - 1) * f (scaleGL d • τ) := by
  rw [ModularForm.slash_apply, σ_eq_refl_of_det_pos val_det_scaleGL_pos]
  simp [mul_comm]

/-- **The defining formula for `V_d`, for a bare function**: the renormalized slash
`d ^ (1 - k) • (f ∣[k] diag(d, 1))` is `τ ↦ f (d τ)`, with no stray power of `d`. This is
`ModularForm.levelRaise_apply` for an `f : ℍ → ℂ` that is not yet known to be a modular form,
which is the situation of the conductor theorem: there the transformation law of `f` is what is
being proved, so `f` cannot be assumed to carry one.

Stated between functions rather than pointwise, because that is the form in which a hypothesis
`⇑g = d ^ (1 - k) • (f ∣[k] diag(d, 1))` is rewritten; `congrFun` gives the values. It is not a
`simp` lemma: `Pi.smul_apply` takes the pointwise left-hand side out of simp-normal form. -/
lemma smul_slash_scaleGL_eq [NeZero d] (k : ℤ) (f : ℍ → ℂ) :
    (d : ℂ) ^ (1 - k) • (f ∣[k] scaleGL d) = fun τ ↦ f (scaleGL d • τ) := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  funext τ
  rw [Pi.smul_apply, smul_eq_mul, slash_scaleGL_apply, ← mul_assoc, ← zpow_add₀ hd]
  simp

/-! ### The level-raising operator -/

section LevelRaise

variable {𝒢 𝒢' 𝒢'' : Subgroup (GL (Fin 2) ℝ)}

/-- Membership in `diag(d,1)⁻¹ 𝒢 diag(d,1)`, spelled out as a conjugation condition. -/
lemma mem_conjAct_inv_scaleGL_iff [NeZero d] {g : GL (Fin 2) ℝ} :
    g ∈ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒢 ↔ scaleGL d * g * (scaleGL d)⁻¹ ∈ 𝒢 := by
  rw [map_inv, 𝒢.mem_inv_pointwise_smul_iff, ConjAct.toConjAct_smul]

namespace ModularForm

/-- The level-raising (degeneracy) operator `V_d`, `(V_d f) τ = f (d τ)`, as a map from modular
forms for `𝒢` to modular forms for a group `𝒢'` conjugated into `𝒢` by `diag(d, 1)`. -/
def levelRaise [𝒢'.HasDetOne] (d : ℕ) [NeZero d]
    (h : 𝒢' ≤ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒢) (f : ModularForm 𝒢 k) : ModularForm 𝒢' k :=
  ((d : ℂ) ^ (1 - k)) • _root_.ModularForm.restrict h (_root_.ModularForm.translate f (scaleGL d))

lemma coe_levelRaise [𝒢'.HasDetOne] [NeZero d]
    (h : 𝒢' ≤ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒢) (f : ModularForm 𝒢 k) :
    ⇑(levelRaise d h f) = (d : ℂ) ^ (1 - k) • (⇑f ∣[k] scaleGL d) := by
  unfold levelRaise
  rw [FunLike.coe_smul, _root_.ModularForm.coe_restrict, _root_.ModularForm.coe_translate]

/-- **The defining formula for `V_d`**: `(V_d f) τ = f (d τ)`, with no stray power of `d`.
The algebraic properties of `V_d` all follow from this by `ext`. -/
@[simp]
lemma levelRaise_apply [𝒢'.HasDetOne] [NeZero d]
    (h : 𝒢' ≤ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒢) (f : ModularForm 𝒢 k) (τ : ℍ) :
    levelRaise d h f τ = f (scaleGL d • τ) :=
  congrFun ((coe_levelRaise h f).trans (smul_slash_scaleGL_eq k f)) τ

/-- The level-raising operator, as a `ℂ`-linear map. -/
def levelRaiseₗ [𝒢.HasDetOne] [𝒢'.HasDetOne] (d : ℕ) [NeZero d]
    (h : 𝒢' ≤ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒢) :
    ModularForm 𝒢 k →ₗ[ℂ] ModularForm 𝒢' k where
  toFun := levelRaise d h
  map_add' f g := by ext τ; simp
  map_smul' c f := by ext τ; simp

@[simp]
lemma levelRaiseₗ_apply [𝒢.HasDetOne] [𝒢'.HasDetOne] (d : ℕ) [NeZero d]
    (h : 𝒢' ≤ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒢) (f : ModularForm 𝒢 k) :
    levelRaiseₗ d h f = levelRaise d h f := (rfl)

-- Not `@[simp]`: `ModularForm.levelRaise_one` already rewrites the left-hand side to
-- `restrict _ f`, so the `simpNF` linter reports that the left-hand side is not in simp normal
-- form.

end ModularForm

namespace CuspForm

-- Not `@[simp]`: `CuspForm.levelRaise_one` already rewrites the left-hand side to
-- `restrict _ f`, so the `simpNF` linter reports that the left-hand side is not in simp normal
-- form.

end CuspForm

end LevelRaise

/-! ### Level transport for the congruence subgroups -/

section Transport

/-- Whenever `d * M ∣ N`, the `conjScale` rearrangement of a matrix `γ ∈ Γ₀(N)` lies in
`Γ₀(M)` (and is realized by `diag(d, 1)`-conjugation when `d ≠ 0`), while preserving the
lower-right entry: the diamond label of `γ` is read along the reduction
`(ZMod N)ˣ → (ZMod M)ˣ`. -/
lemma exists_conjScale_mem_Gamma0_of_dvd (d M N : ℕ) (hdvd : d * M ∣ N) (γ : ↥(Gamma0 N)) :
    ∃ (c : ℤ) (hc : (γ : SL(2, ℤ)) 1 0 = d * c) (hm : conjScale d γ c hc ∈ Gamma0 M),
      (Gamma0Map M).toHomUnits ⟨conjScale d γ c hc, hm⟩ =
        ZMod.unitsMap ((Dvd.intro_left d rfl).trans hdvd) ((Gamma0Map N).toHomUnits γ) := by
  obtain ⟨t, ht⟩ :=
    Int.natCast_mul d M ▸ mem_Gamma0_iff_dvd.mp (Gamma0_le_Gamma0_of_dvd hdvd γ.property)
  refine ⟨_, ht.trans (mul_assoc _ _ _), mem_Gamma0_iff_dvd.mpr (by simp), ?_⟩
  ext
  simp [Gamma0Map_apply, ZMod.unitsMap_val, ZMod.cast_intCast ((Dvd.intro_left d rfl).trans hdvd)]

/-- **Level transport for `Γ₁`**: conjugation by `diag(d, 1)` carries `Γ₁(dM)` into `Γ₁(M)`.
This is what makes `V_d` a map `M_k(Γ₁(M)) → M_k(Γ₁(dM))`. -/
theorem Gamma1_map_le_conjAct_scaleGL (M d : ℕ) [NeZero d] :
    ((Gamma1 (d * M)).map (mapGL ℝ) : Subgroup (GL (Fin 2) ℝ)) ≤
      ConjAct.toConjAct (scaleGL d)⁻¹ • ((Gamma1 M).map (mapGL ℝ)) := by
  rintro _ ⟨γ, hγ, rfl⟩
  rw [mem_conjAct_inv_scaleGL_iff]
  obtain ⟨c, hc, hm, -⟩ :=
    exists_conjScale_mem_Gamma0_of_dvd d M _ dvd_rfl ⟨γ, Gamma1_in_Gamma0 _ hγ⟩
  refine ⟨_, mem_Gamma1_iff.mpr ⟨hm, ?_⟩, (mapGL_conjScale γ c hc).symm⟩
  -- `conjScale` keeps the lower-right entry, whose congruence only needs reading modulo the
  -- divisor `M` of `dM`
  rw [conjScale_apply_one_one]
  exact (mem_Gamma1_iff.mp (Gamma1_le_Gamma1_of_dvd (Nat.dvd_mul_left M d) hγ)).2

/-- **Level transport at a divisor.** Whenever `d * M ∣ N`, conjugation by `diag(d, 1)` carries
`Γ₁(N)` into `Γ₁(M)`: this is what makes `V_d` a map `S_k(Γ₁(M)) → S_k(Γ₁(N))`, not only for
`N = d * M` but for every multiple of it. -/
theorem Gamma1_map_le_conjAct_scaleGL_of_dvd {M d N : ℕ} [NeZero d] (h : d * M ∣ N) :
    ((Gamma1 N).map (mapGL ℝ) : Subgroup (GL (Fin 2) ℝ)) ≤
      ConjAct.toConjAct (scaleGL d)⁻¹ • ((Gamma1 M).map (mapGL ℝ)) :=
  (Gamma1_map_le_Gamma1_map_of_dvd h).trans (Gamma1_map_le_conjAct_scaleGL M d)

end Transport

/-! ### The conjugate of `Γ₁(N)` by `diag(q, 1)` -/

section Gamma1Conj

variable {q N M : ℕ}

end Gamma1Conj

/-! ### The `T`-factorisation of `Γ₀(N / l)` -/

section TFactor

end TFactor

/-! ### Slashing a level-raise, and the transport of the nebentypus -/

section Slash

variable {𝒢 𝒢' : Subgroup (GL (Fin 2) ℝ)}

/-- Slashing by `diag(d, 1)` and then by an integral matrix `γ` whose lower-left entry is
divisible by `d` is slashing by the conjugate matrix `conjScale d γ` and then by `diag(d, 1)`. -/
lemma slash_scaleGL_slash_mapGL [NeZero d] (F : ℍ → ℂ) (γ : SL(2, ℤ)) {c : ℤ}
    (hc : γ 1 0 = d * c) :
    (F ∣[k] scaleGL d) ∣[k] mapGL ℝ γ =
      (F ∣[k] mapGL ℝ (conjScale d γ c hc)) ∣[k] scaleGL d := by
  rw [← SlashAction.slash_mul, ← SlashAction.slash_mul,
    mul_inv_eq_iff_eq_mul.mp (mapGL_conjScale γ c hc)]

end Slash

/-! ### Descending along the level-raise -/

section Descent

end Descent

/-! ### The nebentypus character of a level-raise -/

section Nebentypus

/-- **The nebentypus of a raised function.** For `d * M ∣ N`, the slash by `diag(d, 1)` carries
`functionCharSpace k χ` at level `M` into that of `χ ∘ (ZMod N)ˣ → (ZMod M)ˣ` at level `N`. -/
theorem slash_scaleGL_mem_functionCharSpace_of_dvd {M d N : ℕ} [NeZero d] (hdvd : d * M ∣ N)
    {χ : (ZMod M)ˣ →* ℂˣ} {f : ℍ → ℂ} (hf : f ∈ functionCharSpace k χ) :
    f ∣[k] scaleGL d ∈
      functionCharSpace k (χ.comp (ZMod.unitsMap ((Dvd.intro_left d rfl).trans hdvd))) := by
  refine (mem_functionCharSpace_iff _ _ _).mpr fun γ ↦ ?_
  obtain ⟨c, hc, hm, heq⟩ := exists_conjScale_mem_Gamma0_of_dvd d M N hdvd γ
  rw [slash_scaleGL_slash_mapGL f γ hc, slash_mapGL_eq_smul_of_mem_functionCharSpace hf ⟨_, hm⟩,
    ModularForm.smul_slash_of_det_pos k val_det_scaleGL_pos, heq, MonoidHom.comp_apply]

/-- **The nebentypus of a level-raise.** For `d * M ∣ N`, `V_d` carries `M_k(Γ₁(M), χ)` into
`M_k(Γ₁(N), χ ∘ (ZMod N)ˣ → (ZMod M)ˣ)`: the character of `V_d f` at level `N` is the character
of `f` read along the reduction map. The target level is any multiple of `d * M`. -/
theorem ModularForm.levelRaise_mem_modFormCharSpace_of_dvd {M d N : ℕ} [NeZero d]
    (hdvd : d * M ∣ N) (χ : (ZMod M)ˣ →* ℂˣ)
    {f : ModularForm ((Gamma1 M).map (mapGL ℝ)) k} (hf : f ∈ modFormCharSpace k χ) :
    levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd hdvd) f ∈
      modFormCharSpace k (χ.comp (ZMod.unitsMap ((Dvd.intro_left d rfl).trans hdvd))) := by
  rw [← coe_mem_functionCharSpace_iff, ModularForm.coe_levelRaise]
  exact Submodule.smul_mem _ _ (slash_scaleGL_mem_functionCharSpace_of_dvd hdvd
    ((coe_mem_functionCharSpace_iff k χ f).mpr hf))

end Nebentypus

/-! ### The nebentypus character of a level restriction -/

section Restriction

end Restriction

/-! ### The `q`-expansion of a level-raise -/

section QExpansion

variable {𝒢 𝒢' : Subgroup (GL (Fin 2) ℝ)}

/-- Scaling the argument by `d` raises the local parameter at the cusp `∞`, of any width `h`, to
the `d`-th power: `q_h(d τ) = q_h(τ) ^ d`. -/
lemma qParam_scaleGL_smul [NeZero d] (h : ℝ) (τ : ℍ) :
    Function.Periodic.qParam h ((scaleGL d • τ : ℍ) : ℂ) =
      Function.Periodic.qParam h (τ : ℂ) ^ d := by
  simp only [Function.Periodic.qParam, coe_scaleGL_smul]
  rw [← Complex.exp_nat_mul]
  ring_nf

/-- **A level-raise is `1`-periodic through `ofComplex`.** If `d` is a strict period of `𝒢` (for
instance if `1` is), then `V_d f ∘ ofComplex` is `1`-periodic, for any target group `𝒢'` admitted
by `hle`. -/
theorem _root_.ModularForm.periodic_comp_ofComplex_levelRaise [𝒢'.HasDetOne] [NeZero d]
    (h𝒢 : (d : ℝ) ∈ 𝒢.strictPeriods)
    (hle : 𝒢' ≤ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒢) (f : ModularForm 𝒢 k) :
    Periodic (⇑(ModularForm.levelRaise d hle f) ∘ ofComplex) 1 := by
  refine UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ ?_
  simp only [ModularForm.levelRaise_apply, scaleGL_smul_vadd, mul_one]
  rw [SlashInvariantForm.vAdd_apply_of_mem_strictPeriods f _ h𝒢]

/-- **The `q`-parameter function of a level-raise is analytic at the cusp `∞`.** If `d` is a
strict period of `𝒢` (for instance if `1` is), the cusp function `cuspFunction 1 (V_d f)` of a
level-raise is analytic at `0`, for any target group `𝒢'` admitted by `hle`. -/
theorem _root_.ModularForm.analyticAt_cuspFunction_levelRaise [𝒢'.HasDetOne] [NeZero d]
    (h𝒢 : (d : ℝ) ∈ 𝒢.strictPeriods)
    (hle : 𝒢' ≤ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒢) (f : ModularForm 𝒢 k) :
    AnalyticAt ℂ (cuspFunction 1 (ModularForm.levelRaise d hle f)) 0 := by
  have : Fact (IsCusp OnePoint.infty 𝒢) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods (by exact_mod_cast NeZero.pos d) h𝒢⟩
  refine analyticAt_cuspFunction_zero one_pos
    (ModularForm.periodic_comp_ofComplex_levelRaise h𝒢 hle f) (ModularFormClass.holo _) ?_
  rw [ModularForm.coe_levelRaise]
  exact (UpperHalfPlane.IsBoundedAtImInfty.slash k (by simp)
    (ModularFormClass.bdd_at_infty f)).const_smul_left _

/-- **The `q`-expansion of a level-raise.** Level-raising substitutes `q ↦ q ^ d` in the
`q`-expansion, which on power series is `PowerSeries.expand d`. -/
theorem ModularForm.qExpansion_levelRaise [𝒢'.HasDetOne] [NeZero d]
    (h𝒢 : (1 : ℝ) ∈ 𝒢.strictPeriods)
    (hle : 𝒢' ≤ ConjAct.toConjAct (scaleGL d)⁻¹ • 𝒢) (f : ModularForm 𝒢 k) :
    qExpansion 1 (ModularForm.levelRaise d hle f) =
      (qExpansion 1 f).expand d (NeZero.ne d) := by
  have hd : d ≠ 0 := NeZero.ne d
  have : Fact (IsCusp OnePoint.infty 𝒢) := ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos h𝒢⟩
  have key : ∀ τ : ℍ, HasSum (fun m ↦ ((qExpansion 1 f).expand d hd).coeff m •
      Function.Periodic.qParam 1 (τ : ℂ) ^ m)
      (ModularForm.levelRaise d hle f τ) := by
    intro τ
    have h1 := ModularForm.hasSum_qExpansion f (h := 1) one_pos h𝒢 (scaleGL d • τ)
    rw [ModularForm.levelRaise_apply]
    refine (Function.Injective.hasSum_iff (mul_right_injective₀ hd) ?_).mp ?_
    · intro m hm
      have : ¬ d ∣ m := fun ⟨j, hj⟩ ↦ hm ⟨j, hj.symm⟩
      simp [PowerSeries.coeff_expand_of_not_dvd _ hd _ this]
    · refine h1.congr_fun fun m ↦ ?_
      simp only [Function.comp_apply, PowerSeries.coeff_expand_mul, smul_eq_mul, pow_mul,
        ← qParam_scaleGL_smul]
  have hana := ModularForm.analyticAt_cuspFunction_levelRaise (by simpa using nsmul_mem h𝒢 d) hle f
  exact PowerSeries.ext fun n ↦
    (_root_.UpperHalfPlane.qExpansion_coeff_unique _ one_pos hana key n).symm

end QExpansion

end TauCeti

end
