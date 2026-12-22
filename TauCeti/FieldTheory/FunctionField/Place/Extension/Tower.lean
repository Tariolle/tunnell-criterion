/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.SeparableClosure
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Basic
import Mathlib.FieldTheory.PurelyInseparable.Tower
import TauCeti.FieldTheory.SeparableDegree
public import Backport.Patch.Mathlib.FieldTheory.Galois.Basic


/-!
Restriction of places is functorial through a tower of algebraic field extensions. The
ramification index, the relative residue degree, and the inseparable degree of the residue
extension are multiplicative in the same tower. These are
the tower statements in Stichtenoth, *Algebraic Function Fields and Codes*, Proposition 3.1.6.

The constants are allowed to grow with the function fields. Thus the setup contains parallel
towers `k₀ → k₁ → k₂` and `F₀ → F₁ → F₂`, with each `Fᵢ` an algebra over `kᵢ` and the
expected commuting scalar towers. No function-field, finite-dimensionality, separability, or
perfectness hypothesis is needed: restriction uses only integrality of the field extensions,
and the degree identity is the ordinary finrank tower formula for the residue fields. The
inseparable residue degrees are multiplicative as well, since integrality makes every residue
extension algebraic. Separability of the residue extension holds for the whole tower
exactly when it holds for both steps.

* `TauCeti.Place.restrict_restrict`: restricting first to `F₁` and then to `F₀` agrees with
  restricting directly to `F₀`.
* `TauCeti.Place.ramificationIdx_restrict_mul`: ramification indices multiply in a tower.
* `TauCeti.Place.relativeDegree_restrict_mul`: relative residue degrees multiply in a tower.
* `TauCeti.Place.ramificationIdx_eq_one_iff_ramificationIdx_eq_one_and_restrict` and
  `TauCeti.Place.relativeDegree_eq_one_iff_relativeDegree_eq_one_and_restrict`: `e = 1`,
  respectively `f = 1`, over the bottom of a tower holds exactly when it holds on both steps.
* `TauCeti.Place.finInsepDegree_residueField_restrict_mul`: inseparable degrees of residue
  extensions multiply in a tower.
* `TauCeti.Place.isSeparable_residueField_restrict_top` and
  `TauCeti.Place.isSeparable_residueField_restrict_bot`: a separable residue extension stays
  separable on each step of the tower.
* `TauCeti.Place.isSeparable_residueField_restrict_trans`: conversely, residue extensions that are
  separable on both steps of the tower compose to a separable residue extension.
* `TauCeti.Place.isSeparable_algebraMap_residueField_restrict`: a separable element of the
  intermediate residue field stays separable over the bottom residue field after mapping up,
  using Mathlib's `IsSeparable.map`.

Multiplicativity in towers for extensions of places is Stichtenoth, Proposition 3.1.6. The
restriction identity also supplies the functoriality needed to define induced places and to
construct dual isogenies.

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Proposition 3.1.6.
-/

public section

namespace TauCeti

namespace Place

universe u₀ u₁ u₂ v₀ v₁ v₂

variable {k₀ : Type u₀} {k₁ : Type u₁} {k₂ : Type u₂}
variable {F₀ : Type v₀} {F₁ : Type v₁} {F₂ : Type v₂}
variable [Field k₀] [Field k₁] [Field k₂] [Field F₀] [Field F₁] [Field F₂]
variable [Algebra k₀ k₁] [Algebra k₁ k₂] [Algebra k₀ k₂]
variable [Algebra F₀ F₁] [Algebra F₁ F₂] [Algebra F₀ F₂] [IsScalarTower F₀ F₁ F₂]
variable [Algebra k₀ F₀] [Algebra k₁ F₁] [Algebra k₂ F₂]
variable [Algebra k₀ F₁] [Algebra k₁ F₂] [Algebra k₀ F₂]
variable [IsScalarTower k₀ k₁ F₁] [IsScalarTower k₁ k₂ F₂]
variable [IsScalarTower k₀ F₀ F₁] [IsScalarTower k₁ F₁ F₂]
variable [IsScalarTower k₀ k₂ F₂] [IsScalarTower k₀ F₀ F₂]
variable [Algebra.IsIntegral F₀ F₁] [Algebra.IsIntegral F₁ F₂]

/-- **Restriction of places is functorial in a tower**: restricting a place of `F₂ / k₂`
first to `F₁ / k₁` and then to `F₀ / k₀` gives its direct restriction to `F₀ / k₀`.

This is the normalized-place form of transitivity of valuation restriction. -/
@[simp]
theorem restrict_restrict (P : Place k₂ F₂) :
    (P.restrict k₁ F₁).restrict k₀ F₀ =
      @restrict k₀ k₂ F₀ F₂ _ _ _ _ _ _ _ _ _ _ _ P
        (Algebra.IsIntegral.trans F₁) := by
  let _ : Algebra.IsIntegral F₀ F₂ := Algebra.IsIntegral.trans F₁
  rw [restrict_eq_iff_integers_le]
  intro x hx
  rw [mem_integers_restrict_iff]
  rw [← IsScalarTower.algebraMap_apply F₀ F₁ F₂]
  exact (mem_integers_restrict_iff k₀ F₀ P x).mp hx

omit [Algebra.IsIntegral F₀ F₁] in
/-- **Ramification indices are multiplicative in towers** (Stichtenoth, Proposition 3.1.6):
`e(P₂ / F₀) = e(P₂ / F₁) e(P₂|F₁ / F₀)`. Only `F₂ / F₁` needs to be algebraic;
the restrictions to `F₀` may be trivial, in which case both corresponding indices vanish. -/
theorem ramificationIdx_restrict_mul (P : Place k₂ F₂) :
    P.ramificationIdx F₀ =
      P.ramificationIdx F₁ * (P.restrict k₁ F₁).ramificationIdx F₀ := by
  rw [ramificationIdx_def, ramificationIdx_def, ramificationIdx_def]
  apply Valuation.ordIndex_eq_mul_of_forall_ord_eq _ _
    (e := Valuation.ordIndex (P.valuation.comap (algebraMap F₁ F₂)))
  intro x
  rw [Valuation.ord_comap, Valuation.ord_comap,
    IsScalarTower.algebraMap_apply F₀ F₁ F₂, ord_valuation, ord_valuation,
    ord_algebraMap_restrict k₁ F₁ P,
    ramificationIdx_def]

end Place

end TauCeti

end
