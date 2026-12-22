/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.DiamondOperators
public import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
public import TauCeti.NumberTheory.ModularForms.QExpansion.Order
public import Mathlib.Data.ZMod.QuotientGroup
public import TauCeti.NumberTheory.ModularForms.Norm.Trace
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.NumberTheory.Modular
public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action
public import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
public import TauCeti.NumberTheory.Modular.Orbits
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
public import Mathlib.NumberTheory.ModularForms.ProperlyDiscontinuous
public import Mathlib.Topology.Algebra.Group.DiscontinuousSubgroup
public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Algebra.Group.Submonoid.MulAction
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.GroupAction.IterateAct
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.LocallyFinite
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Analysis.Meromorphic.NormalForm
public import TauCeti.NumberTheory.ModularForms.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.Algebra.Group.Action.Sum
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.NumberTheory.ModularForms.NormTrace
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.NumberTheory.Modular.ConjugateTranslation
import Mathlib.Analysis.Analytic.ConvergenceRadius
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection.FinTwo
public import Backport.Patch.Mathlib.NumberTheory.ModularForms.NormTrace


/-!
For an arithmetic subgroup `Γ` of determinant one (that is, contained in `SL₂(ℝ)`) and
`γ ∈ SL₂(ℤ)`, the constant term of a modular form at the cusp
represented by `γ` is the constant coefficient of the q-expansion of `f ∣ γ`.  We package this as
a linear functional.  We index by every representative, avoiding a choice of cusp
representatives; the common vanishing condition is intrinsic.  Bundling all of them gives the
linear map `ModularForm.constantTerms` to `SL₂(ℤ) → ℂ`.

For any subgroup of finite relative index in `SL₂(ℤ)`, constant terms are also indexed by
`CuspTranslationOrbit`, using the full-coset convention. For slash-invariant forms they are
independent of the representative coset; for modular forms they equal the zeroth q-expansion
coefficients in the orbit widths.
At arithmetic determinant-one levels their common kernel is the cusp-form submodule.

The constant term at `γ` depends only on the cusp `γ ∞` and on the sign of `γ`: it is unchanged
when `γ` is multiplied on the left by an element of `Γ` or on the right by a power of
`T = [1, 1; 0, 1]`, and replacing `γ` by `-γ` multiplies it by `(-1)^k`. When `Γ` contains the
principal congruence subgroup `Γ(N)`, which is normal in `SL₂(ℤ)`, it therefore depends only on
the bottom row of `γ⁻¹` modulo `N`: for `γ = [a, b; c, d]` this row is `(-c, a)`, which encodes
the cusp `a / c` modulo `N`.

The common kernel of these functionals is exactly the cusp-form submodule.  Restricting this
statement to a nebentypus space identifies the image of `S_k(N, χ)` inside `M_k(N, χ)` with the
common kernel there.  This is the linear-algebraic interface used to compare cusp forms with
Eisenstein series through their constant terms.

* `ModularForm.qExpansionAt`: the `q`-expansion at the cusp represented by an element of
  `SL₂(ℤ)`, as a linear map to power series.
* `ModularForm.constantTermAt`: the constant-term functional attached to an element of
  `SL₂(ℤ)`, the constant coefficient of `ModularForm.qExpansionAt`.
* `ModularForm.constantTerms`: all constant terms at once, as a linear map to `SL₂(ℤ) → ℂ`.
* `TauCeti.constantTermsAtDivisors`: constant terms at the divisor representatives `1/d`
  of `Γ₀(N)`, available at every nonzero level.
* `TauCeti.ModularForm.constantTermAtCuspTranslationOrbit`: the constant term indexed by a cusp
  translation orbit.

* `ModularForm.qExpansionAt_mul`: the `q`-expansion at a cusp is multiplicative.
* `ModularForm.qExpansionAt_mul_left`, `ModularForm.qExpansionAt_neg`,
  `ModularForm.qExpansionAt_SL2Z`: the dependence of the `q`-expansion at a cusp on the
  representative, and collapse to `qExpansion 1` at level one.
* `ModularForm.qExpansionAt_diamondOp`: diamond operators act on the `q`-expansions at the
  cusps by left multiplication of cusp representatives.
* `ModularForm.exists_qExpansion_translate_eq_expand_qExpansionAt`: at a strict period `N` of
  the cusp, the expansion of `f ∣ γ` is `ModularForm.qExpansionAt γ f` in the variable `q ^ m`,
  where `m` is `N` divided by the width of the cusp. On a group containing `Γ(N)` this compares
  the expansions at all cusps at the one common period `N`.
* `ModularForm.tendsto_translate_constantTermAt`: `f ∣ γ` tends to the constant term at `i∞`.
* `ModularForm.constantTermAt_mul_left`, `ModularForm.constantTermAt_mul_T_zpow`,
  `ModularForm.constantTermAt_neg`, `ModularForm.constantTermAt_mul_of_c_eq_zero`: the
  dependence of the constant term on the representative.
* `ModularForm.constantTermAt_mul`: the constant term at a cusp is multiplicative.
* `ModularForm.constantTermAt_eq_zero_of_odd`: in odd weight the constant term vanishes at a cusp
  whose stabilizer in `Γ` contains a conjugate of some `-Tʲ`, such as an irregular cusp.
* `ModularForm.constantTermAt_diamondOp`: diamond operators act on constant terms by left
  multiplication of cusp representatives.
* `ModularForm.nebentypusConstantTermSubspace`: functions on cusp representatives that
  transform with a fixed nebentypus under `Γ₀(N)`.
* `ModularForm.constantTermAt_eq_of_vecMul_inv_eq`: on a group containing `Γ(N)`, the constant
  term at `γ` depends only on the bottom row of `γ⁻¹` modulo `N`.
* `ModularForm.mem_cuspFormSubmodule_iff_constantTermAt_eq_zero`: a modular form is cuspidal if
  and only if every translated constant term vanishes.
* `ModularForm.ker_constantTerms`: the kernel of `constantTerms` is the cusp-form submodule.
* `TauCeti.ModularForm.constantTermAtCuspTranslationOrbit_mk_mapGL`: identifies an integral
  coset's orbit constant term with the constant term at the cusp represented by the inverse matrix.
* `ModularForm.constantTermAtCuspTranslationOrbit_mul`: the constant term at a cusp translation
  orbit is multiplicative.
* `TauCeti.ModularForm.mem_cuspFormSubmodule_iff_constantTermAtCuspTranslationOrbit_eq_zero`:
  a modular form is cuspidal if and only if all its cusp translation orbit constant terms vanish.
* `TauCeti.mem_range_cuspToModFormCharSpace_iff_constantTermAt_eq_zero`: the same
  characterization inside a nebentypus space.
* `TauCeti.range_cuspToModFormCharSpace_eq_ker_constantTerms`: the image of `S_k(N, χ)` in
  `M_k(N, χ)` is the kernel of `constantTerms` restricted to `M_k(N, χ)`.

* [F. Diamond and J. Shurman, *A First Course in Modular Forms*][diamondshurman2005], §3.1.
-/

public section

noncomputable section

open Complex CongruenceSubgroup Filter Matrix Matrix.SpecialLinearGroup ModularForm OnePoint TauCeti
  UpperHalfPlane
open scoped CongruenceSubgroup MatrixGroups Pointwise Topology

section CuspTranslationOrbits

open UpperHalfPlane Filter Function SlashInvariantForm
open scoped MatrixGroups Topology ModularForm

namespace TauCeti.ModularForm

variable {𝒢 : Subgroup (GL (Fin 2) ℝ)} [𝒢.IsFiniteRelIndex 𝒮ℒ]
variable {F : Type*} [FunLike F ℍ ℂ] {k : ℤ}

section SlashInvariant

variable [SlashInvariantFormClass F 𝒢 k]

end SlashInvariant

variable [ModularFormClass F 𝒢 k]

end TauCeti.ModularForm

end CuspTranslationOrbits

namespace ModularForm

variable {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}

private local instance isArithmeticConjMapGL [Γ.IsArithmetic] (γ : SL(2, ℤ)) :
    (ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • Γ).IsArithmetic := by
  simpa [← (Rat.castHom ℝ).algebraMap_toAlgebra, map_inv, map_mapGL]
    using Subgroup.IsArithmetic.conj Γ (mapGL ℚ γ)⁻¹

variable [Γ.HasDetOne] [Γ.IsArithmetic]

/-- The `q`-expansion of `f` at the cusp represented by `γ ∈ SL₂(ℤ)`, as a linear map.

It is the `q`-expansion of the translate `f ∣ γ`, in the canonical strict width at infinity of
the conjugated arithmetic subgroup. -/
def qExpansionAt (γ : SL(2, ℤ)) : ModularForm Γ k →ₗ[ℂ] PowerSeries ℂ :=
  let Γγ := ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • Γ
  (TauCeti.ModularForm.qExpansionLinearMap
      (Γγ.strictWidthInfty_pos_iff.mpr Fact.out) Γγ.strictWidthInfty_mem_strictPeriods k).comp
    (translateₗ (mapGL ℝ γ) (by simp))

/-- The `q`-expansion at the cusp represented by `γ` is the `q`-expansion of the translate. -/
lemma qExpansionAt_apply (γ : SL(2, ℤ)) (f : ModularForm Γ k) :
    qExpansionAt γ f =
      qExpansion (ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • Γ).strictWidthInfty
        (translate f (mapGL ℝ γ)) := by
  rw [qExpansionAt, LinearMap.comp_apply, TauCeti.ModularForm.qExpansionLinearMap_apply,
    translateₗ_apply]

/-- At the identity representative, the `q`-expansion at the cusp is the `q`-expansion at `∞`. -/
@[simp]
lemma qExpansionAt_one (f : ModularForm Γ k) :
    qExpansionAt 1 f = qExpansion Γ.strictWidthInfty f := by
  simp only [qExpansionAt_apply, coe_translate, map_one, inv_one, one_smul,
    SlashAction.slash_one]

/-- The constant term of `f` at the cusp represented by `γ ∈ SL₂(ℤ)`, as a linear functional.

It is the constant coefficient of the `q`-expansion at that cusp. -/
def constantTermAt (γ : SL(2, ℤ)) : ModularForm Γ k →ₗ[ℂ] ℂ :=
  (PowerSeries.coeff 0).comp (qExpansionAt γ)

/-- The constant term at `γ` is the constant coefficient of the `q`-expansion at `γ`. -/
lemma constantTermAt_eq_coeff_zero_qExpansionAt (γ : SL(2, ℤ)) (f : ModularForm Γ k) :
    constantTermAt γ f = (qExpansionAt γ f).coeff 0 := by
  rw [constantTermAt, LinearMap.comp_apply]

/-- The constant-term functional evaluates to the constant coefficient of the translated
q-expansion. -/
@[simp]
lemma constantTermAt_apply (γ : SL(2, ℤ)) (f : ModularForm Γ k) :
    constantTermAt γ f =
      (qExpansion (ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • Γ).strictWidthInfty
        (translate f (mapGL ℝ γ))).coeff 0 := by
  rw [constantTermAt_eq_coeff_zero_qExpansionAt, qExpansionAt_apply]

/-- The constant term is the value at infinity of the translated modular form. -/
lemma constantTermAt_eq_valueAtInfty (γ : SL(2, ℤ)) (f : ModularForm Γ k) :
    constantTermAt γ f = valueAtInfty (translate f (mapGL ℝ γ)) := by
  let Γγ := ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • Γ
  have hw : 0 < Γγ.strictWidthInfty := Γγ.strictWidthInfty_pos_iff.mpr Fact.out
  rw [constantTermAt_apply, qExpansion_coeff_zero hw
    (ModularFormClass.analyticAt_cuspFunction_zero (translate f (mapGL ℝ γ)) hw
      Γγ.strictWidthInfty_mem_strictPeriods)
    (SlashInvariantFormClass.periodic_comp_ofComplex (translate f (mapGL ℝ γ))
      Γγ.strictWidthInfty_mem_strictPeriods)]

end ModularForm

namespace TauCeti

variable {N : ℕ}

variable [NeZero N] {k : ℤ} {χ : (ZMod N)ˣ →* ℂˣ}

end TauCeti

namespace TauCeti.ModularForm

open _root_.ModularForm _root_.Matrix.SpecialLinearGroup
open UpperHalfPlane _root_.SlashInvariantForm
open scoped MatrixGroups ModularForm

variable {𝒢 : Subgroup (GL (Fin 2) ℝ)} [𝒢.IsArithmetic] [𝒢.HasDetOne] {k : ℤ}

end TauCeti.ModularForm

namespace ModularForm

open TauCeti.ModularForm Matrix.SpecialLinearGroup
open scoped MatrixGroups

variable {𝒢 : Subgroup (GL (Fin 2) ℝ)} [𝒢.IsArithmetic] [𝒢.HasDetOne]

end ModularForm
