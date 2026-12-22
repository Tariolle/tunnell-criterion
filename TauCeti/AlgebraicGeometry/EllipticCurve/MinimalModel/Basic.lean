/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralModel
import TauCeti.AlgebraicGeometry.EllipticCurve.NodePolynomial
public import Backport.Patch.Mathlib.Algebra.Order.Group.Cyclic
public import Backport.Patch.Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Endomorphism
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.RingTheory.FractionalIdeal.Basic
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Backport.Patch.Mathlib.RingTheory.Localization.NumDen
public import Backport.Patch.Mathlib.RingTheory.Valuation.Basic
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
Mathlib defines `WeierstrassCurve.IsMinimal` by a maximality property — the valuation of the
discriminant is maximal among all integral models isomorphic to the given one — and derives
minimality only from that property or from a class that already extends it. Establishing it for a
*given* equation therefore means quantifying over every change of variables, which is not something
a caller can discharge by hand.

This file supplies the cheapest sufficient conditions — an integral Weierstrass equation whose `c₄`
is a **unit** at the place, or whose discriminant has valuation **less than `12`**, is already
minimal — and then the comparison any two minimal models admit: they have the same discriminant
valuation, so a change of variables between them has a scaling factor of valuation `1`, and they
have the same `c₄` valuation too.

* `WeierstrassCurve.isMinimal_of_valuation_c₄_eq_one`: over the fraction field of a discrete
  valuation ring, an integral Weierstrass equation with `v (c₄) = 1` is minimal.
* `WeierstrassCurve.isMinimal_of_exp_neg_twelve_lt_valuation_Δ`: so is one with
  `v (Δ) > exp (-12)`, that is with additive discriminant valuation less than `12`.
* `WeierstrassCurve.isMinimal_of_valuation_Δ_eq_one`: in particular, so is one with `v (Δ) = 1`.
* `WeierstrassCurve.isMinimal_baseChange_of_isUnit_Δ_or_isUnit_c₄`: the unit criteria for an
  equation given over `R`, whose discriminant or `c₄` is a unit.
* `WeierstrassCurve.isMinimal_baseChange_of_not_pow_twelve_dvd_Δ`: an equation over `R` whose
  discriminant is not divisible by `ϖ ^ 12` is minimal.
* `WeierstrassCurve.exists_smul_eq_minimal`: Mathlib's chosen minimal equation is obtained by a
  change of variables.
* `WeierstrassCurve.isElliptic_minimal` and `WeierstrassCurve.j_minimal`: so the chosen minimal
  equation of an elliptic curve is elliptic, with the same `j`-invariant.
* `WeierstrassCurve.exists_smul_minimal_eq_of_smul_eq`: Mathlib's chosen minimal equation reaches
  every equation in its orbit by a change of variables.
* `WeierstrassCurve.exists_smul_minimal_eq_minimal`: chosen minimal equations of isomorphic
  equations are related by a change of variables.
* `WeierstrassCurve.valuation_Δ_le_of_isMinimal_smul`: no integral model in the orbit of a minimal
  model has larger `v (Δ)`.
* `WeierstrassCurve.valuation_Δ_eq_of_isMinimal_smul`: two minimal models related by a change of
  variables have equal `v (Δ)`.
* `WeierstrassCurve.isMinimal_of_valuation_Δ_eq_of_isMinimal_smul`: conversely, an integral model
  attaining that valuation is minimal.
* `WeierstrassCurve.valuation_Δ_baseChange_smul` and
  `WeierstrassCurve.valuation_c₄_baseChange_smul`: a change of variables defined over `R` preserves
  the valuations of `Δ` and `c₄`.
* `WeierstrassCurve.isMinimal_baseChange_smul`: so it carries a minimal model to a minimal model.
* `WeierstrassCurve.reduction_baseChange_smul`: and its residue transforms the reduction.
* `WeierstrassCurve.hasMultiplicativeReduction_baseChange_smul_iff`,
  `WeierstrassCurve.hasAdditiveReduction_baseChange_smul_iff` and
  `WeierstrassCurve.hasSplitMultiplicativeReduction_baseChange_smul_iff`: the reduction types are
  invariant under it.
* `WeierstrassCurve.valuation_u_eq_one_of_isMinimal_smul`: for an elliptic curve, the scaling
  factor of such a change of variables satisfies `v (u) = 1`.
* `WeierstrassCurve.valuation_c₄_eq_of_isMinimal_smul`: hence the two minimal models have equal
  `v (c₄)`.
* `WeierstrassCurve.hasAdditiveReduction_iff_of_isMinimal_smul`: so they have additive reduction
  together.
* `WeierstrassCurve.VariableChange.exists_unit_algebraMap_eq_u_of_isMinimal_smul`: the scaling
  factor is the image of a unit of the discrete valuation ring.
* `VariableChange.exists_baseChange_eq_and_smul_integralModel_eq_of_isMinimal_smul`: so the
  change of variables is defined over `R` and relates the two integral models.
* `WeierstrassCurve.exists_smul_reduction_eq_of_isMinimal_smul`: the reductions of two minimal
  models are related by a change of variables over the residue field.
* `WeierstrassCurve.valuation_Δ_minimal_smul` and
  `WeierstrassCurve.valuation_c₄_minimal_smul`: the chosen minimal equations of isomorphic curves
  have the same discriminant and `c₄` valuations.
* `WeierstrassCurve.hasGoodReduction_minimal_smul_iff` and
  `WeierstrassCurve.HasGoodReduction.hasGoodReduction_minimal`: good reduction of the chosen
  minimal equation is a property of the curve, and holds whenever some equation has good
  reduction.
* `WeierstrassCurve.hasGoodReduction_iff_isUnit_integralModel_Δ`: an integral equation has good
  reduction exactly when its integral discriminant is a unit, and then it is elliptic
  (`WeierstrassCurve.HasGoodReduction.isElliptic`). For an equation over a ring `A → R`,
  `WeierstrassCurve.hasGoodReduction_baseChange_iff_isUnit_algebraMap_Δ` reads this on the image
  of its discriminant in `R`.
* `WeierstrassCurve.hasMultiplicativeReduction_iff_not_isUnit_integralModel_Δ_and_isUnit_c₄`: it
  has multiplicative reduction exactly when its integral discriminant is not a unit and its
  integral `c₄` is.
* `WeierstrassCurve.HasGoodReduction.baseChange` and `WeierstrassCurve.reduction_baseChange`:
  good reduction is preserved by base change along a map of discrete valuation rings, and the
  reduction of the base change is the base change of the reduction.
* `WeierstrassCurve.hasGoodReduction_baseChange_iff` and
  `WeierstrassCurve.hasMultiplicativeReduction_baseChange_iff`: along a local map of discrete
  valuation rings, good and multiplicative reduction of an integral equation are unchanged.
* `WeierstrassCurve.HasMultiplicativeReduction.of_isMinimal_smul` and
  `WeierstrassCurve.HasSplitMultiplicativeReduction.of_isMinimal_smul`: multiplicative and split
  multiplicative reduction transfer along a change of variables between minimal models.

`valuation_u_eq_one_of_isMinimal_smul` and
`VariableChange.exists_unit_algebraMap_eq_u_of_isMinimal_smul` supply the unit needed for descent.
Turning that into a change of variables actually *defined* over `R` is the job of Mathlib's
`WeierstrassCurve.variableChange_integral_of_u_integral`, which also consumes integrality of both
models. A change of variables defined over `R` is one the reduction can see, and that is
what carries split multiplicativity across.

The hypothesis is stated through the adic valuation of `W.c₄ : K`, matching how Mathlib phrases
`WeierstrassCurve.HasMultiplicativeReduction`, whose `multiplicativeReduction` field is exactly
`valuation K (maximalIdeal R) W.c₄ = 1`. That class *extends* `IsMinimal`, so the implication is
not needed to go from multiplicative reduction to minimality — it is needed in the other
direction, to **construct** `HasMultiplicativeReduction` for an equation one has only computed
`c₄` and `Δ` for. That is the shape a quadratic twist arrives in: twisting by a discriminant that
is a unit scales `c₄` by a unit square, so the twist's `c₄` valuation is again `1`, and this
criterion is what turns that computation into minimality of the twisted model.

The two criteria are the unit-`c₄` case and the discriminant case of the sufficient condition
"`v (c₄) < 4` or `v (Δ) < 12` implies minimal" of Silverman, *The Arithmetic of Elliptic
Curves*, Remark VII.1.1. Both proofs are direct. A change of variables scales `c₄` by `u⁻⁴` and
`Δ` by `u⁻¹²`. In the unit-`c₄` case, integrality of the transformed model bounds `v (u⁻⁴)` by
`1`, hence `v (u⁻¹²) ≤ 1`, so no change of variables can raise the discriminant's valuation. In
the discriminant case, a change of variables with `v (u⁻¹) > 1` has `v (u⁻¹) ≥ exp 1`, since the
valuation is discrete, so it would multiply `v (Δ) > exp (-12)` by at least `exp 12` and leave a
non-integral discriminant.

Ported from FLT, https://github.com/ImperialCollegeLondon/FLT
@ `bc2fe8ff7396469a16c2a6d51d6117f5825d93a0` (Apache-2.0), file
`FLT/Mathlib/AlgebraicGeometry/EllipticCurve/Reduction.lean`, by Kevin Buzzard — the source commit
is FLT PR #1088, "Quadratic twist to split multiplicative reduction". Five declarations are taken
from it:

* `isMinimal_of_valuation_c₄_eq_one`;
* `valuation_Δ_aux_smul_le`, here `valuation_Δ_le_of_isMinimal_smul`;
* `valuation_Δ_eq_of_isMinimal_smul`;
* `valuation_u_eq_one_of_isMinimal_smul`;
* `HasSplitMultiplicativeReduction.of_isMinimal_smul`.

The source declaration `HasSplitMultiplicativeReduction.of_isMinimal_smul` no longer exists at
FLT's current head (`9deae05a`), which drops that development entirely; the pinned revision above
is the record of it. It is absent from Mathlib too, whose `IsMinimal` API stops at the pairwise
exclusion of the reduction types and never compares two minimal models.
-/

public section

namespace WeierstrassCurve

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- **An integral Weierstrass equation whose discriminant has additive valuation less than `12` is
minimal.** This is the discriminant case of Silverman, *AEC*, Remark VII.1.1.

The hypothesis is stated multiplicatively, through the adic valuation of `W.Δ : K` with values in
`ℤᵐ⁰`: the inequality `exp (-12) < v (Δ)` says exactly that the additive valuation of `Δ` (its
order at the place) is less than `12`. For an equation with coefficients in `R`,
`isMinimal_baseChange_of_not_pow_twelve_dvd_Δ` reads the same condition as `¬ ϖ ^ 12 ∣ Δ`. -/
theorem isMinimal_of_exp_neg_twelve_lt_valuation_Δ (W : WeierstrassCurve K) [IsIntegral R W]
    (hΔ : WithZero.exp (-12) < valuation K (maximalIdeal R) W.Δ) : IsMinimal R W := by
  refine ⟨⟨by simpa using ‹IsIntegral R W›, ?_⟩⟩
  intro C hC _
  simp only [one_smul, ← Subtype.coe_le_coe, valuation_Δ_aux_eq_of_isIntegral R (C • W),
    valuation_Δ_aux_eq_of_isIntegral R W]
  have hint : valuation K (maximalIdeal R) (C • W).Δ ≤ 1 := by
    simpa [← integralModel_Δ_eq R (C • W)] using valuation_le_one _ _
  rw [variableChange_Δ, map_mul, map_pow] at hint ⊢
  refine mul_le_of_le_one_left' (pow_le_one' (not_lt.1 fun hu ↦ hint.not_gt ?_) 12)
  -- A valuation in `ℤᵐ⁰` greater than `1` is at least `exp 1`.
  have hu := (WithZero.lt_mul_exp_iff_le one_ne_zero).not.2 hu.not_ge
  rw [one_mul, not_lt] at hu
  calc 1 = WithZero.exp 1 ^ 12 * WithZero.exp (-12) := by
        rw [← WithZero.exp_nsmul, ← WithZero.exp_add]; norm_num
    _ < WithZero.exp 1 ^ 12 * valuation K (maximalIdeal R) W.Δ :=
        mul_lt_mul_of_pos_left hΔ (by simp)
    _ ≤ _ := mul_le_mul_left (pow_le_pow_left₀ zero_le hu 12) _

/-- **An integral Weierstrass equation whose discriminant is a unit at the place is minimal.** This
is the `v (Δ) = 0` case of `isMinimal_of_exp_neg_twelve_lt_valuation_Δ`. -/
theorem isMinimal_of_valuation_Δ_eq_one (W : WeierstrassCurve K) [IsIntegral R W]
    (hΔ : valuation K (maximalIdeal R) W.Δ = 1) : IsMinimal R W :=
  isMinimal_of_exp_neg_twelve_lt_valuation_Δ R W (by simp [hΔ])

/-- **An equation over `R` whose discriminant is not divisible by `ϖ ^ 12` is minimal over `R`.**
This is `isMinimal_of_exp_neg_twelve_lt_valuation_Δ` for an equation whose coefficients are given
in `R`, with the valuation condition read as a divisibility. -/
theorem isMinimal_baseChange_of_not_pow_twelve_dvd_Δ (W : WeierstrassCurve R) {ϖ : R}
    (hϖ : Irreducible ϖ) (h : ¬ ϖ ^ 12 ∣ W.Δ) : IsMinimal R (W.baseChange K) := by
  have : IsIntegral R (W.baseChange K) := ⟨⟨W, rfl⟩⟩
  refine isMinimal_of_exp_neg_twelve_lt_valuation_Δ R _ ?_
  have hΔ : W.Δ ≠ 0 := fun h₀ ↦ h (h₀ ▸ dvd_zero _)
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (addVal_eq_top_iff.not.2 hΔ)
  have hn12 : n < 12 := by
    by_contra h'
    refine h (addVal_le_iff_dvd.1 ?_)
    rw [addVal_pow, addVal_uniformizer hϖ, ← hn, nsmul_one]
    exact_mod_cast not_lt.1 h'
  rw [baseChange, map_Δ, valuation_of_algebraMap, intValuation_maximalIdeal, ← hn,
    ENat.recTopCoe_natCast, ← WithZero.exp_eq_coe_ofAdd, WithZero.inv_exp, WithZero.exp_lt_exp]
  omega

/-- **Mathlib's chosen minimal equation lies in the variable-change orbit.** The equation
`W.minimal R` is obtained from `W` by a change of variables. -/
theorem exists_smul_eq_minimal (W : WeierstrassCurve K) :
    ∃ C : VariableChange K, C • W = W.minimal R :=
  ⟨_, rfl⟩

/-! ### Comparing two minimal models

`IsMinimal` says the discriminant valuation is maximal among integral models. Two minimal models of
the same curve therefore pin each other: each is at least as good as the other, so their
valuations agree, and the change of variables between them can only scale `Δ` by a unit. -/

/-- **A minimal model maximises the discriminant valuation in its orbit**: every integral model
obtained from it by a change of variables has discriminant of at most that valuation. This is the
`valuation`-level reading of Mathlib's `IsMinimal`, whose `MaximalFor` phrasing speaks of
`valuation_Δ_aux` and of the orbit of a fixed equation. -/
theorem valuation_Δ_le_of_isMinimal_smul {W₁ W₂ : WeierstrassCurve K} [hm : IsMinimal R W₁]
    [IsIntegral R W₂] (D : VariableChange K) (hD : D • W₁ = W₂) :
    valuation K (maximalIdeal R) W₂.Δ ≤ valuation K (maximalIdeal R) W₁.Δ := by
  have hint : IsIntegral R (D • W₁) := by rw [hD]; infer_instance
  have h : valuation_Δ_aux R (D • W₁) ≤ valuation_Δ_aux R ((1 : VariableChange K) • W₁) :=
    (le_total (valuation_Δ_aux R ((1 : VariableChange K) • W₁)) (valuation_Δ_aux R (D • W₁))).elim
      (hm.val_Δ_maximal.2 hint) id
  rw [hD, one_smul] at h
  rw [← valuation_Δ_aux_eq_of_isIntegral R W₂, ← valuation_Δ_aux_eq_of_isIntegral R W₁,
    Subtype.coe_le_coe]
  exact h

/-- **Two minimal models related by a change of variables have the same discriminant valuation.**
So `v (Δ)` is an invariant of the curve at this place rather than of the chosen model: any two
minimal models of the same curve agree on it, and a consumer may read it off whichever model it
holds. -/
theorem valuation_Δ_eq_of_isMinimal_smul {W₁ W₂ : WeierstrassCurve K} [IsMinimal R W₁]
    [IsMinimal R W₂] (D : VariableChange K) (hD : D • W₁ = W₂) :
    valuation K (maximalIdeal R) W₂.Δ = valuation K (maximalIdeal R) W₁.Δ :=
  -- Antisymmetry: `D` carries `W₁` to `W₂` and `D⁻¹` carries `W₂` back, and by minimality neither
  -- direction can increase the valuation.
  le_antisymm (valuation_Δ_le_of_isMinimal_smul R D hD)
    (valuation_Δ_le_of_isMinimal_smul R D⁻¹ (by rw [← hD, inv_smul_smul]))

/-- **The scaling factor of a change of variables between two minimal models of an elliptic curve
has valuation `1`.** Over a discrete valuation ring that says `u` is a **unit**: it and its inverse
are both integral, so such a change of variables is as integral as its coordinates allow. This is
the hypothesis `variableChange_integral_of_u_integral` asks for, and hence the step by
which a property of the reduction transfers between two minimal models of one curve. -/
theorem valuation_u_eq_one_of_isMinimal_smul {W₁ W₂ : WeierstrassCurve K} [IsMinimal R W₁]
    [IsMinimal R W₂] [W₁.IsElliptic] (D : VariableChange K) (hD : D • W₁ = W₂) :
    valuation K (maximalIdeal R) ↑D.u = 1 := by
  -- A change of variables scales `Δ` by `u⁻¹²`. The two discriminant valuations agree and are
  -- nonzero, so `v (u)¹² = 1`, and the value group is torsion-free.
  have hΔ0 : valuation K (maximalIdeal R) W₁.Δ ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr W₁.isUnit_Δ.ne_zero
  have h12 : valuation K (maximalIdeal R) ↑D.u ^ 12 = 1 := by
    have key : valuation K (maximalIdeal R) W₁.Δ
        = (valuation K (maximalIdeal R) ↑D.u)⁻¹ ^ 12 * valuation K (maximalIdeal R) W₁.Δ := by
      conv_lhs => rw [← valuation_Δ_eq_of_isMinimal_smul R D hD, ← hD, variableChange_Δ]
      rw [map_mul, map_pow, Units.val_inv_eq_inv_val, map_inv₀]
    have h1 : (valuation K (maximalIdeal R) ↑D.u)⁻¹ ^ 12 = 1 :=
      mul_right_cancel₀ hΔ0 (key.symm.trans (one_mul _).symm)
    rw [inv_pow] at h1
    exact inv_eq_one.mp h1
  exact (pow_eq_one_iff_of_nonneg zero_le (by norm_num)).mp h12

/-- **Two minimal models of an elliptic curve related by a change of variables have the same `c₄`
valuation**, since the change of variables scales `c₄` by `u⁻⁴` with `v (u) = 1`. -/
theorem valuation_c₄_eq_of_isMinimal_smul {W₁ W₂ : WeierstrassCurve K} [IsMinimal R W₁]
    [IsMinimal R W₂] [W₁.IsElliptic] (D : VariableChange K) (hD : D • W₁ = W₂) :
    valuation K (maximalIdeal R) W₂.c₄ = valuation K (maximalIdeal R) W₁.c₄ := by
  rw [← hD, variableChange_c₄, map_mul, map_pow, Units.val_inv_eq_inv_val, map_inv₀,
    valuation_u_eq_one_of_isMinimal_smul R D hD]
  simp

/-- **Additive reduction is an isomorphism invariant of minimal models.** Two minimal models of an
elliptic curve related by a change of variables have the same valuations of `Δ` and of `c₄`, so
they have additive reduction together. -/
theorem hasAdditiveReduction_iff_of_isMinimal_smul {W₁ W₂ : WeierstrassCurve K} [IsMinimal R W₁]
    [IsMinimal R W₂] [W₁.IsElliptic] (D : VariableChange K) (hD : D • W₁ = W₂) :
    W₂.HasAdditiveReduction R ↔ W₁.HasAdditiveReduction R := by
  simp only [hasAdditiveReduction_iff, valuation_Δ_eq_of_isMinimal_smul R D hD,
    valuation_c₄_eq_of_isMinimal_smul R D hD, ‹IsMinimal R W₁›, ‹IsMinimal R W₂›, true_and]

namespace VariableChange

/-- The scaling factor between two minimal elliptic equations is the image of a unit of the
discrete valuation ring. -/
theorem exists_unit_algebraMap_eq_u_of_isMinimal_smul {W₁ W₂ : WeierstrassCurve K}
    [IsMinimal R W₁] [IsMinimal R W₂] [W₁.IsElliptic] (D : VariableChange K)
    (hD : D • W₁ = W₂) : ∃ u₀ : Rˣ, algebraMap R K u₀ = D.u := by
  obtain ⟨u₀, hau⟩ := associated_of_valuation_eq (A := R) 1 (↑D.u : K)
    (by rw [map_one]; exact (valuation_u_eq_one_of_isMinimal_smul R D hD).symm)
  rw [Units.smul_def, Algebra.smul_def, mul_one] at hau
  exact ⟨u₀, hau⟩

/-- **A change of variables between two minimal elliptic equations is defined over `R`, and it
carries one integral model to the other.** Its scaling factor is the image of a unit, so it
descends to a change of variables `C` over `R`, and since `R → K` is injective `C` relates the
integral models themselves. A property of integral models that is invariant under changes of
variables over `R`, such as one read off the reduction, is therefore shared by all minimal models
of an elliptic curve (Silverman, *AEC*, Proposition VII.1.3(b)). -/
theorem exists_baseChange_eq_and_smul_integralModel_eq_of_isMinimal_smul
    {W₁ W₂ : WeierstrassCurve K} [IsMinimal R W₁] [IsMinimal R W₂] [W₁.IsElliptic]
    (D : VariableChange K) (hD : D • W₁ = W₂) :
    ∃ C : VariableChange R, C.baseChange K = D ∧ C • W₁.integralModel R = W₂.integralModel R := by
  obtain ⟨u₀, hau⟩ := exists_unit_algebraMap_eq_u_of_isMinimal_smul R D hD
  obtain ⟨C, hC⟩ := variableChange_integral_of_u_integral hD hau
  refine ⟨C, hC, (integralModel_eq_of_baseChange_eq ?_).symm⟩
  rw [WeierstrassCurve.baseChange, ← map_variableChange]
  exact (congrArg₂ (· • ·) hC (baseChange_integralModel_eq R W₁)).trans hD

end VariableChange

/-- **The reductions of two minimal models of an elliptic curve are related by a change of
variables over the residue field**, namely the reduction of the integral change of variables
between their integral models. So every property of the reduction that is invariant under changes
of variables, such as being elliptic, ordinary or supersingular, depends only on the curve. -/
theorem exists_smul_reduction_eq_of_isMinimal_smul {W₁ W₂ : WeierstrassCurve K}
    [IsMinimal R W₁] [IsMinimal R W₂] [W₁.IsElliptic] (D : VariableChange K) (hD : D • W₁ = W₂) :
    ∃ C : VariableChange (IsLocalRing.ResidueField R), C • W₁.reduction R = W₂.reduction R := by
  obtain ⟨C, -, hC⟩ :=
    VariableChange.exists_baseChange_eq_and_smul_integralModel_eq_of_isMinimal_smul R D hD
  exact ⟨C.map (IsLocalRing.residue R), by rw [reduction, reduction, ← hC, map_variableChange]⟩

/-- The chosen minimal equation has good reduction exactly when its discriminant is a unit at the
place. -/
theorem hasGoodReduction_minimal_iff (W : WeierstrassCurve K) :
    (W.minimal R).HasGoodReduction R ↔ valuation K (maximalIdeal R) (W.minimal R).Δ = 1 :=
  ⟨fun h ↦ h.goodReduction, fun h ↦ ⟨h⟩⟩

/-- An equation with good reduction has a chosen minimal equation with good reduction. -/
theorem HasGoodReduction.hasGoodReduction_minimal {W : WeierstrassCurve K}
    (h : W.HasGoodReduction R) : (W.minimal R).HasGoodReduction R := by
  have := h.toIsMinimal
  obtain ⟨C, hC⟩ := W.exists_smul_eq_minimal R
  rw [hasGoodReduction_minimal_iff, valuation_Δ_eq_of_isMinimal_smul R C hC]
  exact h.goodReduction

/-- **An integral equation has good reduction exactly when the discriminant of its integral model
is a unit.** Such an equation is automatically minimal, so no minimality hypothesis appears. -/
theorem hasGoodReduction_iff_isUnit_integralModel_Δ (W : WeierstrassCurve K) [IsIntegral R W] :
    W.HasGoodReduction R ↔ IsUnit (W.integralModel R).Δ := by
  have hval : valuation K (maximalIdeal R) W.Δ = 1 ↔ IsUnit (W.integralModel R).Δ := by
    rw [← integralModel_Δ_eq R W]
    exact (maximalIdeal R).valuation_eq_one_iff_notMem.trans IsLocalRing.notMem_maximalIdeal
  rw [← hval]
  exact ⟨fun h ↦ h.goodReduction,
    fun h ↦ { toIsMinimal := isMinimal_of_valuation_Δ_eq_one R W h, goodReduction := h }⟩

/-- **An equation with good reduction is elliptic**: its discriminant has valuation `1`, so it is
nonzero. -/
theorem HasGoodReduction.isElliptic {W : WeierstrassCurve K} (h : W.HasGoodReduction R) :
    W.IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr fun h0 ↦ by simpa [h0] using h.goodReduction⟩

section BaseChange

variable (S : Type*) [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
  {L : Type*} [Field L] [Algebra S L] [IsFractionRing S L] [Algebra K L] [Algebra R S]

end BaseChange

end WeierstrassCurve

end
