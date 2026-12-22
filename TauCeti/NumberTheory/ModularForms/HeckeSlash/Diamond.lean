/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.Associativity
public import TauCeti.NumberTheory.HeckeRing.GL2.Gamma1.Basic
public import Mathlib.GroupTheory.DoubleCoset
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
public import TauCeti.NumberTheory.HeckeRing.GL2.Gamma1.CoprimeCosets
public import TauCeti.NumberTheory.ModularForms.DiamondOperators
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Gamma1
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Trace
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
public import Backport.Patch.Mathlib.Algebra.FreeMonoid.Basic
public import Backport.Patch.Mathlib.Algebra.Group.Prod
public import Backport.Patch.Mathlib.Order.Fin.Basic
public import Backport.Patch.Mathlib.Order.Setoid.Basic


/-!
`ModularForms/DiamondOperators.lean` builds `⟨d⟩` by hand, as slashing by any `Γ₀(N)` matrix
with lower-right entry `d`, and shows the result is well defined on `M_k(Γ₁(N))` and on
`S_k(Γ₁(N))`. `HeckeRing/GL2/Gamma1/DiamondCosets.lean` builds, from the same matrix, an
element of the Hecke ring `𝕋 Δ₀(N) Γ₁(N) ℤ`. This file identifies the two:

`heckeSlashGamma1ModularFormEnd k (diamondCosetGamma1 N γ) = diamondOp k d`,

and the same on cusp forms, and — through the `ℤ`-linear action of the Hecke ring — the
unit-indexed form `heckeSlashGamma1RingModularFormLinearMap k (diamondHeckeElem N d) =
diamondOp k d`, again on both modular and cusp forms. So the diamond operators are not a
construction parallel to the Hecke operators: they are the Hecke operators of the double cosets
`Γ₁(N) γ Γ₁(N)` with `γ ∈ Γ₀(N)`, and the identification is a theorem rather than a
definition.

Slashing by a double coset means summing over its right cosets. A diamond coset has exactly
one, `Γ₁(N) γ` (`HeckeRing.GL2.doubleCoset_out_diamondCosetGamma1_eq_iUnion_rightCosets`,
which holds because `Γ₁(N)` is normal in `Γ₀(N)`), so the sum
`heckeSlashSum k (diamondCosetGamma1 N γ) f` has a single summand `f ∣[k] γ` — and that is the
defining formula of `⟨d⟩`. The only remaining step is the `ℚ`-to-`ℝ` bridge
`ModularForm.rat_slash_mapGL`, since the Hecke triples live over `ℚ` and the slash action of a
modular form over `ℝ`.

Nothing here needs the choice-freeness of `⟨d⟩` to be reproved: both sides are computed at the
same representative `γ`, and their independence of it is `DiamondOperators.lean`'s
`coe_diamondOp` on one side and `HeckeRing.GL2.diamondCosetGamma1_eq_iff` on the other.

For `n` prime to `N`, a Bézout identity supplies matrices `A ∈ Γ₀(N)` and `B ∈ Γ₁(N)` that
factor `diag(n, 1)` as `B diag(1, n) A`. Reading this factorization through the trace description
of a Hecke operator proves that the trace of the translate by `diag(n, 1)` is `⟨n⟩⁻¹ Tₙ`. This is
the identity consumed by the Petersson-adjoint argument. This is the standard argument of
Diamond--Shurman, §5.5.

For `n` prime to `N`, every diamond label `d` is carried by a matrix `A ∈ Γ₀(N)` whose
upper-right entry is divisible by `n`; then `diag(1, n) A = A' diag(1, n)` for a second matrix
`A' ∈ Γ₀(N)` of the same label. Moving `A` through the trace description of `Tₙ` proves that
`⟨d⟩` commutes with `Tₙ` (Diamond--Shurman, Proposition 5.2.4), which is used for the nebentypus
specialization.

* `HeckeRing.GL2.heckeSlashSum_diamondCosetGamma1`: the slash sum of a diamond coset is the
  single slash `f ∣[k] γ`, for a form of any of the level-`Γ₁(N)` form classes.
* `HeckeRing.GL2.heckeSlashGamma1ModularFormEnd_diamondCosetGamma1` and
  `HeckeRing.GL2.heckeSlashGamma1CuspFormEnd_diamondCosetGamma1`: **the identification**, on
  `M_k(Γ₁(N))` and on `S_k(Γ₁(N))`.
* `HeckeRing.GL2.heckeSlashGamma1RingModularFormLinearMap_diamondHeckeElem` and
  `HeckeRing.GL2.heckeSlashGamma1CuspRingLinearMap_diamondHeckeElem`: the same statement read on
  the Hecke ring, at the unit-indexed element `⟨d⟩`.
* `HeckeRing.GL2.isFiniteRelIndex_adjugate_natDiagGL`: the finite-relative-index instance
  needed to trace the adjugate translate.
* `HeckeRing.GL2.trace_translate_adjugate_natDiagGL_eq_diamondOp_heckeTNat` and
  `HeckeRing.GL2.trace_translate_adjugate_natDiagGL_eq_diamondOpCusp_heckeTCuspNat`: the
  adjugate trace is `⟨n⟩⁻¹ Tₙ` on modular forms and on cusp forms.
* `HeckeRing.GL2.commute_heckeTNat_diamondOp` and
  `HeckeRing.GL2.commute_heckeTCuspNat_diamondOpCusp`: at every nonzero index, `Tₙ` commutes
  with every diamond operator.
* `HeckeRing.GL2.heckeSlashGamma1ModularFormEnd_diamondCosetGamma1_apply_of_mem_modFormCharSpace`
  and its cusp-form counterpart: on a nebentypus space the diamond coset acts by the scalar
  `χ(d)`.

* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005],
  §§5.2 and 5.5.
* [T. Miyake, *Modular forms*][miyake1989], Theorem 4.5.4.
* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  §3.4.
-/

public section

open Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup TauCeti

open scoped MatrixGroups ModularForm

namespace HeckeRing.GL2

variable {N : ℕ} [NeZero N] (k : ℤ) (g : ↥(Gamma0 N))

section Adjugate

open Matrix DoubleCoset HeckeRing.GLn
open TauCeti (finite_decompQuotient_inv_of_mem_doubleCoset)
open scoped Pointwise

local notation "φ" => Matrix.GeneralLinearGroup.map (n := Fin 2) (algebraMap ℚ ℝ)

variable {n : ℕ} [NeZero n]

omit [NeZero N] [NeZero n] in
/-- The finite relative index required to trace the main involution of `diag(1, n)`. -/
lemma isFiniteRelIndex_adjugate_natDiagGL (hn : n.Coprime N) :
    (ConjAct.toConjAct (φ (natDiagGL 2 ![1, n])).adjugate⁻¹ •
      (Gamma1 N).map (mapGL ℝ)).IsFiniteRelIndex ((Gamma1 N).map (mapGL ℝ)) := by
  by_cases hnN : n ≠ 0 ∧ N ≠ 0
  swap
  · have h1 : natDiagGL 2 ![1, n] = 1 := by
      rcases not_and_or.mp hnN with h | h
      · exact natDiagGL_of_not_pos 2 fun H ↦ by simpa [not_not.mp h] using H 1
      · obtain rfl : n = 1 := by simpa [not_not.mp h] using hn
        exact (congrArg (natDiagGL 2) (funext fun i ↦ by fin_cases i <;> rfl)).trans
          (natDiagGL_one 2)
    rw [h1]
    simp only [map_one, Matrix.GeneralLinearGroup.adjugate_one, inv_one, map_one, one_smul]
    infer_instance
  have : NeZero n := ⟨hnN.1⟩
  have : NeZero N := ⟨hnN.2⟩
  obtain ⟨A, hA, -, B, hB, hadj, -⟩ := exists_adjugate_natDiagGL_eq hn
  have := finite_decompQuotient_inv_of_mem_doubleCoset
    (g := natDiagGL 2 ![1, n]) (H := (Gamma1 N).map (mapGL ℚ))
    (K := (Gamma1 N).map (mapGL ℚ))
    (mem_doubleCoset.mpr
      ⟨1, one_mem _, mapGL ℚ B, Subgroup.mem_map_of_mem _ hB, by rw [one_mul]⟩)
  rw [hadj, conjAct_mapGL_mul_smul_Gamma1 hA]
  infer_instance

/-- The modular-form double coset operator of `diag(n, 1)` is `⟨n⟩⁻¹ Tₙ`. -/
theorem trace_translate_adjugate_natDiagGL_eq_diamondOp_heckeTNat
    (hn : n.Coprime N)
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) k) :
    let _ := isFiniteRelIndex_adjugate_natDiagGL hn
    ModularForm.trace ((Gamma1 N).map (mapGL ℝ))
        (ModularForm.translate f (φ (natDiagGL 2 ![1, n])).adjugate) =
      diamondOp k (ZMod.unitOfCoprime n hn)⁻¹ (heckeTNat k n f) := by
  let _ := isFiniteRelIndex_adjugate_natDiagGL hn
  obtain ⟨A, hA, hAd, B, hB, -, hadj⟩ := exists_adjugate_natDiagGL_eq hn
  have hδ : mapGL ℚ B * natDiagGL 2 ![1, n] ∈
      doubleCoset ((diagCosetGamma1 N n).out : GL (Fin 2) ℚ)
        ((Gamma1 N).map (mapGL ℚ)) ((Gamma1 N).map (mapGL ℚ)) := by
    rw [doubleCoset_out_diagCosetGamma1_eq_doubleCoset_natDiagGL]
    exact mem_doubleCoset.mpr
      ⟨mapGL ℚ B, Subgroup.mem_map_of_mem _ hB, 1, one_mem _, by rw [mul_one]⟩
  have := finite_decompQuotient_inv_of_mem_doubleCoset hδ
  have : (ConjAct.toConjAct (φ (mapGL ℚ B * natDiagGL 2 ![1, n]) * mapGL ℝ A)⁻¹ •
      (Gamma1 N).map (mapGL ℝ)).IsFiniteRelIndex ((Gamma1 N).map (mapGL ℝ)) := hadj ▸ ‹_›
  apply DFunLike.coe_injective
  rw [coe_diamondOp k _ ⟨A, hA⟩ hAd, coe_heckeTNat,
    TauCeti.heckeSlashSum_eq_coe_trace_translate k (diagCosetGamma1 N n) hδ
      (Subgroup.map_mapGL (Gamma1 N)) (Subgroup.map_mapGL (Gamma1 N)),
    ← TauCeti.SlashInvariantForm.coe_trace_translate_mul_of_mem_normalizer _ _
      (mapGL_mem_normalizer_Gamma1_map ℝ ⟨A, hA⟩)]
  refine congrArg DFunLike.coe (TauCeti.SlashInvariantForm.trace_eq_of_eq_of_coe_eq
    (by rw [hadj]) ?_)
  rw [ModularForm.coe_translate, SlashInvariantForm.coe_translate, hadj]

variable (n) in
/-- **Every diamond operator commutes with `Tₙ` on modular forms** (Diamond–Shurman,
Proposition 5.2.4). For every `n ≠ 0` and every `d ∈ (ZMod N)ˣ`, `⟨d⟩` commutes with `Tₙ`
on `M_k(Γ₁(N))`; no condition relating `n` to `N` is needed. A matrix of `Γ₀(N)` with label `d`
and upper-right entry divisible by `n` moves across `diag(1, n)` to another matrix of label `d`
(`exists_natDiagGL_mul_mapGL_eq`), and through the trace description of `Tₙ` this is the
commutation. -/
theorem commute_heckeTNat_diamondOp (d : (ZMod N)ˣ) :
    Commute (heckeTNat k n) (diamondOp k d) := by
  obtain ⟨A, hA, hAd, A', hA', hA'd, hmul⟩ := exists_natDiagGL_mul_mapGL_eq (n := n) d
  have hδ : natDiagGL 2 ![1, n] ∈
      doubleCoset ((diagCosetGamma1 N n).out : GL (Fin 2) ℚ)
        ((Gamma1 N).map (mapGL ℚ)) ((Gamma1 N).map (mapGL ℚ)) := by
    rw [doubleCoset_out_diagCosetGamma1_eq_doubleCoset_natDiagGL]
    exact DoubleCoset.mem_doubleCoset_self _ _ _
  have := finite_decompQuotient_inv_of_mem_doubleCoset hδ
  have : (ConjAct.toConjAct (φ (natDiagGL 2 ![1, n]))⁻¹ •
      (Gamma1 N).map (mapGL ℝ)).IsFiniteRelIndex ((Gamma1 N).map (mapGL ℝ)) := by
    rw [← Subgroup.map_mapGL (S := ℚ) (Gamma1 N)]
    exact TauCeti.isFiniteRelIndex_ratCast_conj
  -- the two translates have the same level, because `A'` normalizes `Γ₁(N)`
  have hlevel : ConjAct.toConjAct (φ (natDiagGL 2 ![1, n]) * mapGL ℝ A)⁻¹ •
      (Gamma1 N).map (mapGL ℝ) =
      ConjAct.toConjAct (φ (natDiagGL 2 ![1, n]))⁻¹ • (Gamma1 N).map (mapGL ℝ) := by
    rw [hmul, conjAct_mapGL_mul_smul_Gamma1 hA']
  have : (ConjAct.toConjAct (φ (natDiagGL 2 ![1, n]) * mapGL ℝ A)⁻¹ •
      (Gamma1 N).map (mapGL ℝ)).IsFiniteRelIndex ((Gamma1 N).map (mapGL ℝ)) := hlevel ▸ ‹_›
  refine LinearMap.ext fun f ↦ DFunLike.coe_injective ?_
  rw [Module.End.mul_apply, Module.End.mul_apply, coe_diamondOp k d ⟨A, hA⟩ hAd, coe_heckeTNat,
    coe_heckeTNat,
    TauCeti.heckeSlashSum_eq_coe_trace_translate k (diagCosetGamma1 N n) hδ
      (Subgroup.map_mapGL (Gamma1 N)) (Subgroup.map_mapGL (Gamma1 N)) f,
    TauCeti.heckeSlashSum_eq_coe_trace_translate k (diagCosetGamma1 N n) hδ
      (Subgroup.map_mapGL (Gamma1 N)) (Subgroup.map_mapGL (Gamma1 N)),
    ← TauCeti.SlashInvariantForm.coe_trace_translate_mul_of_mem_normalizer _ _
      (mapGL_mem_normalizer_Gamma1_map ℝ ⟨A, hA⟩)]
  refine congrArg DFunLike.coe (TauCeti.SlashInvariantForm.trace_eq_of_eq_of_coe_eq
    hlevel.symm ?_)
  rw [SlashInvariantForm.coe_translate, SlashInvariantForm.coe_translate,
    coe_diamondOp k d ⟨A', hA'⟩ hA'd, ← SlashAction.slash_mul, hmul]

end Adjugate

end HeckeRing.GL2

end
