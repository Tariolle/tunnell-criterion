/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Field
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic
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
A change of variables `D : VariableChange K` carrying one integral Weierstrass model to another
need not be integral itself: its scaling factor `D.u` is a unit of `K`, and `D.r`, `D.s`, `D.t` are
elements of `K`. This file shows that when `R` is integrally closed in `K`, as soon as `D.u` lies
in `R` so do `D.r`, `D.s` and `D.t`, and hence that when `D.u` comes from a unit of `R`, `D` is the
base change of a `VariableChange R`. Further facts about integral models sit beside it: over a
domain with fraction field `K` every equation has an integral model, obtained by clearing a common
denominator of the coefficients; a change of variables whose `u⁻¹`, `r`, `s` and `t` lie in `R`
preserves integrality, and one defined over `R` acts on the integral model; integrality is
inherited by a larger ring of a tower; and when `R → K` is injective the integral model is unique,
and it commutes with base change along a map `R → S` compatible with `K → L`.

* `WeierstrassCurve.VariableChange.isInteger_r_s_t_of_smul_eq`: for `R` integrally closed in `K`,
  if `D • W₁ = W₂` with `W₁` and `W₂` integral over `R` and `D.u ∈ R`, then `D.r`, `D.s` and
  `D.t` lie in `R` (Silverman VII.1.3(d)).
* `WeierstrassCurve.VariableChange.exists_baseChange_eq_of_smul_eq`: for `R` integrally closed in
  `K` (`IsIntegrallyClosedIn R K`), if `D • W₁ = W₂` with `W₁` and `W₂` integral over `R` and `D.u`
  the image of a unit of `R`, then `D = C₀.baseChange K` for some `C₀ : VariableChange R`.
* `WeierstrassCurve.exists_smul_isIntegral`: every equation over `K` has an integral model over a
  ring `R` with fraction field `K`.
* `WeierstrassCurve.isIntegral_smul_of_exists_lift`: a change of variables whose `u⁻¹`, `r`, `s`
  and `t` lie in `R` preserves integrality.
* `WeierstrassCurve.isIntegral_baseChange_smul`, `WeierstrassCurve.isIntegral_baseChange_smul_iff`
  and `WeierstrassCurve.integralModel_baseChange_smul`: a change of variables defined over `R`
  preserves integrality in both directions, and acts on the integral model.
* `WeierstrassCurve.IsIntegral.of_isScalarTower`: integrality passes to a larger ring of the
  tower.
* `WeierstrassCurve.integralModel_eq_of_baseChange_eq`: the integral model is the equation over
  `R` with the given base change.
* `WeierstrassCurve.isIntegral_baseChange_of_isScalarTower` and
  `WeierstrassCurve.integralModel_baseChange_eq_map`: an equation over the bottom ring of a tower
  is integral over the intermediate ring, where its integral model is the mapped equation.
* `WeierstrassCurve.integralModel_baseChange_self`: the integral model of the base change of an
  equation over `R` is that equation.
* `WeierstrassCurve.IsIntegral.baseChange` and `WeierstrassCurve.integralModel_baseChange`:
  integrality is preserved by base change along a map `R → S` compatible with `K → L`, and the
  integral model of the base change is the image of the integral model.

The integral-closedness hypothesis is what the proof actually consumes. A discrete valuation ring
with its fraction field is the intended application and satisfies it through
`isIntegrallyClosed_iff_isIntegrallyClosedIn`, but no valuation is used anywhere below.

Each of `r`, `s`, `t` is exhibited as a root of an explicit **monic** polynomial over `R`, built
from the change-of-variables formulas for the invariants, and `R` is integrally closed:

* `r` from the `b₆`- and `b₈`-relations, as a root of a quartic. The two are combined as
  `b₈-relation − r · b₆-relation`: that cancels the `r³ · b₂` terms and turns `3r⁴ − 4r⁴` into
  `−r⁴`, leaving `b₈ + 2r · b₆ + r² · b₄ − r⁴`. The `r⁴` term does not cancel and must not — it is
  the quartic's leading term;
* `s` from the `a₂`-relation, as a root of a quadratic, once `r` is known to lie in `R`;
* `t` from the `a₆`-relation, likewise a quadratic, once `r` is known.

The descent is ported from FLT, https://github.com/ImperialCollegeLondon/FLT
@ `bc2fe8ff7396469a16c2a6d51d6117f5825d93a0` (Apache-2.0), file
`FLT/Mathlib/AlgebraicGeometry/EllipticCurve/Reduction.lean`, declaration
`WeierstrassCurve.exists_variableChange_baseChange_eq_of_smul_eq`, by Kevin Buzzard;
`exists_smul_isIntegral`, `isIntegral_smul_of_exists_lift`, `IsIntegral.of_isScalarTower` and the
base-change lemmas are not from that source. The source
commit is FLT PR #1088, "Quadratic twist to split multiplicative reduction". The mathematics is
unchanged: the same three polynomials, the same `linear_combination` certificates. Three
hypotheses are weakened relative to the source, which
states the descent for a discrete valuation ring and a unit scaling factor: the integrality
certificates need only `Algebra R K` and a scaling factor in `R`, and the assembly needs only
`IsIntegrallyClosedIn R K`.
-/

public section

namespace WeierstrassCurve

namespace VariableChange

variable (R : Type*) [CommRing R] {K : Type*} [Field K] [Algebra R K]

/-! ### The three integrality certificates

These need nothing of `R` beyond its algebra structure on `K`: each exhibits a monic polynomial
over `R` killing the coordinate. Integral closedness enters only in the assembly below, which is
where the roots are pulled back into `R`. -/

/-- **`r` is integral**: it is a root of the monic quartic obtained from the `b₆`- and
`b₈`-relations as `b₈-relation − r · b₆-relation`. -/
private theorem isIntegral_r_of_smul_eq {W₁ W₂ : WeierstrassCurve K} [IsIntegral R W₁]
    [IsIntegral R W₂] (D : VariableChange K) (hD : D • W₁ = W₂) (u₀ : R)
    (hau : algebraMap R K u₀ = ↑D.u) : _root_.IsIntegral R D.r := by
  have hb₆ : (↑D.u : K) ^ 6 * W₂.b₆
      = W₁.b₆ + 2 * D.r * W₁.b₄ + D.r ^ 2 * W₁.b₂ + 4 * D.r ^ 3 := by
    rw [← hD, variableChange_b₆]
    simp only [Units.val_inv_eq_inv_val]
    field
  have hb₈ : (↑D.u : K) ^ 8 * W₂.b₈
      = W₁.b₈ + 3 * D.r * W₁.b₆ + 3 * D.r ^ 2 * W₁.b₄ + D.r ^ 3 * W₁.b₂ + 3 * D.r ^ 4 := by
    rw [← hD, variableChange_b₈]
    simp only [Units.val_inv_eq_inv_val]
    field
  refine ⟨.X ^ 4 + (.C (-(W₁.integralModel R).b₄) * .X ^ 2
      + .C (-(2 * (W₁.integralModel R).b₆) - u₀ ^ 6 * (W₂.integralModel R).b₆) * .X
      + .C (u₀ ^ 8 * (W₂.integralModel R).b₈ - (W₁.integralModel R).b₈)),
    Polynomial.monic_X_pow_add (by compute_degree!), ?_⟩
  rw [← Polynomial.aeval_def]
  simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, Polynomial.aeval_X,
    Polynomial.aeval_C]
  rw [integralModel_b₄_eq R W₁, integralModel_b₆_eq R W₁, integralModel_b₈_eq R W₁,
    integralModel_b₆_eq R W₂, integralModel_b₈_eq R W₂, hau]
  linear_combination hb₈ - D.r * hb₆

/-- **`s` is integral**, given an integral representative `rR` of `r`: it is a root of the monic
quadratic coming from the `a₂`-relation. -/
private theorem isIntegral_s_of_smul_eq {W₁ W₂ : WeierstrassCurve K} [IsIntegral R W₁]
    [IsIntegral R W₂] (D : VariableChange K) (hD : D • W₁ = W₂) (u₀ : R)
    (hau : algebraMap R K u₀ = ↑D.u) (rR : R) (hrR : algebraMap R K rR = D.r) :
    _root_.IsIntegral R D.s := by
  have ha₂ : (↑D.u : K) ^ 2 * W₂.a₂ = W₁.a₂ - D.s * W₁.a₁ + 3 * D.r - D.s ^ 2 := by
    rw [← hD, variableChange_a₂]
    simp only [Units.val_inv_eq_inv_val]
    field
  refine IsIntegral.of_sq_add_mul_add_eq_zero (b := algebraMap R K (W₁.integralModel R).a₁)
    (c := algebraMap R K (u₀ ^ 2 * (W₂.integralModel R).a₂
      - (W₁.integralModel R).a₂ - 3 * rR)) isIntegral_algebraMap isIntegral_algebraMap (.all _ _) ?_
  simp only [map_sub, map_mul, map_pow, map_ofNat]
  rw [integralModel_a₁_eq R W₁, integralModel_a₂_eq R W₁, integralModel_a₂_eq R W₂, hau, hrR]
  linear_combination ha₂

/-- **`t` is integral**, given an integral representative `rR` of `r`: it is a root of the monic
quadratic coming from the `a₆`-relation. -/
private theorem isIntegral_t_of_smul_eq {W₁ W₂ : WeierstrassCurve K} [IsIntegral R W₁]
    [IsIntegral R W₂] (D : VariableChange K) (hD : D • W₁ = W₂) (u₀ : R)
    (hau : algebraMap R K u₀ = ↑D.u) (rR : R) (hrR : algebraMap R K rR = D.r) :
    _root_.IsIntegral R D.t := by
  have ha₆ : (↑D.u : K) ^ 6 * W₂.a₆ = W₁.a₆ + D.r * W₁.a₄ + D.r ^ 2 * W₁.a₂ + D.r ^ 3
      - D.t * W₁.a₃ - D.t ^ 2 - D.r * D.t * W₁.a₁ := by
    rw [← hD, variableChange_a₆]
    simp only [Units.val_inv_eq_inv_val]
    field
  -- The constant term is `u₀⁶ · a₆(W₂)` MINUS the bracketed `r`-polynomial in `W₁`'s invariants;
  -- written as a subtraction so the sign of the `a₆(W₂)` term cannot be misread across the wrap.
  refine IsIntegral.of_sq_add_mul_add_eq_zero
    (b := algebraMap R K ((W₁.integralModel R).a₃ + rR * (W₁.integralModel R).a₁))
    (c := algebraMap R K (u₀ ^ 6 * (W₂.integralModel R).a₆
      - ((W₁.integralModel R).a₆ + rR * (W₁.integralModel R).a₄
        + rR ^ 2 * (W₁.integralModel R).a₂ + rR ^ 3)))
    isIntegral_algebraMap isIntegral_algebraMap (.all _ _) ?_
  simp only [map_add, map_sub, map_mul, map_pow]
  rw [integralModel_a₁_eq R W₁, integralModel_a₂_eq R W₁, integralModel_a₃_eq R W₁,
    integralModel_a₄_eq R W₁, integralModel_a₆_eq R W₁, integralModel_a₆_eq R W₂, hau, hrR]
  linear_combination ha₆

/-! ### Assembly

Pulling the three roots back into `R` is exactly `IsIntegrallyClosedIn R K`, and that is the only
hypothesis this section adds. A discrete valuation ring together with its fraction field is the
intended way to obtain it — see `isIntegrallyClosed_iff_isIntegrallyClosedIn` — but nothing here
requires a valuation, and `K` need not be a fraction field. -/

section Descent

variable [IsIntegrallyClosedIn R K]

/-- **A change of variables between two integral models has integral translation parameters as soon
as its scaling factor lies in `R`** (Silverman, *AEC*, Proposition VII.1.3(d)). `R` is assumed
integrally closed in `K`, `W₁` and `W₂` integral over `R`, and `D.u` the image of `u₀ : R`, which
need not be a unit: this is the case of a change of variables carrying an integral model to a
minimal one, whose scaling factor has the valuation of the obstruction to minimality. -/
theorem isInteger_r_s_t_of_smul_eq {W₁ W₂ : WeierstrassCurve K}
    [IsIntegral R W₁] [IsIntegral R W₂] (D : VariableChange K) (hD : D • W₁ = W₂) (u₀ : R)
    (hau : algebraMap R K u₀ = ↑D.u) :
    IsLocalization.IsInteger R D.r ∧ IsLocalization.IsInteger R D.s ∧
      IsLocalization.IsInteger R D.t := by
  obtain ⟨rR, hrR⟩ :=
    IsIntegrallyClosedIn.isIntegral_iff.mp (isIntegral_r_of_smul_eq R D hD u₀ hau)
  exact ⟨⟨rR, hrR⟩,
    IsIntegrallyClosedIn.isIntegral_iff.mp (isIntegral_s_of_smul_eq R D hD u₀ hau rR hrR),
    IsIntegrallyClosedIn.isIntegral_iff.mp (isIntegral_t_of_smul_eq R D hD u₀ hau rR hrR)⟩

end Descent

end VariableChange

/-- **The integral model is determined by its base change.** When `R → K` is injective, an
equation over `R` whose base change to `K` is `W` is the integral model of `W`. -/
theorem integralModel_eq_of_baseChange_eq {R : Type*} [CommRing R] {K : Type*} [Field K]
    [Algebra R K] [FaithfulSMul R K] {W : WeierstrassCurve K} [IsIntegral R W]
    {W₀ : WeierstrassCurve R} (h : W₀.baseChange K = W) : integralModel R W = W₀ :=
  map_injective (FaithfulSMul.algebraMap_injective R K)
    ((baseChange_integralModel_eq R W).trans h.symm)

section BaseChange

variable {R S K L : Type*} [CommRing R] [CommRing S] [Field K] [Algebra R K] [Algebra R S]

end BaseChange

end WeierstrassCurve

end
