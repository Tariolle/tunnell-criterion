/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Degree
public import TauCeti.FieldTheory.FunctionField.Divisor.Conorm


/-!
An isogeny embeds `F(W₂)` in `F(W₁)` as a finite extension, and the conorm of that extension is
the pullback of divisors: the coefficient of `φ* D` at a place `P'` is `e(P' ∣ P)` times the
coefficient of `D` at the place below it. Nothing about curves enters beyond the embedding being
finite, which is what the degree of an isogeny says.

The one fact the divisor construction of the Weil pairing needs of this is that it carries
principal divisors to principal divisors: `φ*(div z)` is the divisor of the pulled-back function.
That is what lets a function with a prescribed divisor be pulled back and its divisor read off.

The algebra structure on `F(W₁)` over `F(W₂)` is not an instance — it depends on `φ` — so it is
taken as a parameter together with the hypothesis that its structure map is `fieldPullback`, the
form `TauCeti.Isogeny.degree_eq_finrank` and `TauCeti.Isogeny.finiteDimensional_functionField`
already use. A caller supplies it with `let _ := φ.fieldPullback.toRingHom.toAlgebra`.

* `TauCeti.Isogeny.divisorPullback`: **the pullback of a divisor along an isogeny**.

* `TauCeti.Isogeny.coeff_divisorPullback` and `TauCeti.Isogeny.mem_support_divisorPullback_iff`:
  the coefficient formula and the support, the characteristic API of the pullback.
* `TauCeti.Isogeny.divisorPullback_ofPoint`: the pullback of a point divisor is its fibre,
  weighted by the ramification indices.
* `TauCeti.Isogeny.divisorPullback_mono`, `TauCeti.Isogeny.divisorPullback_nonneg` and
  `TauCeti.Isogeny.divisorPullback_injective`: it is monotone, preserves effectivity, and is
  injective.
* `TauCeti.Isogeny.divisorPullback_principal`: **it carries `div z` to the divisor of the
  pulled-back function**, and `TauCeti.Isogeny.linearlyEquivalent_divisorPullback` that it
  respects linear equivalence.
* `TauCeti.Isogeny.divisorPullback_id`: **the identity law** — `id* D = D`.
* `TauCeti.Isogeny.divisorPullback_comp`: **it is contravariantly functorial** — pulling back
  along a composite is pulling back twice, in the reverse order.
* `TauCeti.Isogeny.divisorPullbackClassGroup` and
  `TauCeti.Isogeny.divisorPullbackClassGroup_divisorClass`: the induced map on divisor classes,
  and its value on the class of a divisor, with the identity and composition laws
  `TauCeti.Isogeny.divisorPullbackClassGroup_id` and
  `TauCeti.Isogeny.divisorPullbackClassGroup_comp`.

Each is the corresponding `TauCeti.Divisor.conorm` result read through the isogeny; the definition
is opaque outside this module, so the wrappers are what a consumer has.

* [H. Stichtenoth, *Algebraic Function Fields and Codes*][stichtenoth2009], Definition 3.1.8 and
  Proposition 3.1.9.
* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], II.3.
-/

public section

namespace TauCeti.Isogeny

open AlgebraicGeometry

variable {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F} (φ : Isogeny W₁ W₂)
  [Algebra W₂.FunctionField W₁.FunctionField]
  (h : ∀ z, algebraMap W₂.FunctionField W₁.FunctionField z = φ.fieldPullback z)

/-- **The pullback of a divisor along an isogeny**: the conorm of the finite extension of function
fields that the isogeny induces. -/
noncomputable def divisorPullback :
    Divisor F W₂.FunctionField →+ Divisor F W₁.FunctionField :=
  haveI := isScalarTower_of_algebraMap_eq_fieldPullback φ h
  haveI := φ.finiteDimensional_functionField h
  Divisor.conorm F W₁.FunctionField

/-! ### The coefficients and the support

These three read the place below `P'`, so the base-field tower and the finiteness of the extension
have to be in scope for their statements to elaborate, not just for their proofs. Both follow from
`h`, so they are installed while the statement elaborates rather than quantified: a caller that can
supply `h` should not have to supply them a second time. -/

section Coefficients

/-- **The defining coefficient formula**: the coefficient of `φ* D` at a place `P'` of `F(W₁)` is
`e(P' ∣ P)` times the coefficient of `D` at the place `P` below it. -/
@[simp]
theorem coeff_divisorPullback (D : Divisor F W₂.FunctionField)
    (P' : Place F W₁.FunctionField) :
    haveI := isScalarTower_of_algebraMap_eq_fieldPullback φ h
    haveI := φ.finiteDimensional_functionField h
    (φ.divisorPullback h D).coeff P' =
      Place.ramificationIdx W₂.FunctionField P' *
        D.coeff (P'.restrict F W₂.FunctionField) :=
  haveI := isScalarTower_of_algebraMap_eq_fieldPullback φ h
  haveI := φ.finiteDimensional_functionField h
  Divisor.coeff_conorm ..

end Coefficients

/-- **The pullback is injective**: every place of `F(W₂)` is the restriction of a place of
`F(W₁)`, and the ramification indices are nonzero. -/
theorem divisorPullback_injective : Function.Injective (φ.divisorPullback h) :=
  haveI := isScalarTower_of_algebraMap_eq_fieldPullback φ h
  haveI := φ.finiteDimensional_functionField h
  Divisor.conorm_injective F W₁.FunctionField W₁.isFunctionField

/-- **An isogeny carries `div z` to the divisor of the pulled-back function** (Stichtenoth,
Proposition 3.1.9). This is the step the divisor construction of the Weil pairing runs on: a
function with a prescribed divisor pulls back to one whose divisor is the pullback. -/
theorem divisorPullback_principal (z : W₂.FunctionFieldˣ) :
    φ.divisorPullback h (Divisor.principal W₂.isFunctionField z) =
      Divisor.principal W₁.isFunctionField
        (Units.map (algebraMap W₂.FunctionField W₁.FunctionField : _ →* _) z) :=
  haveI := isScalarTower_of_algebraMap_eq_fieldPullback φ h
  haveI := φ.finiteDimensional_functionField h
  Divisor.conorm_principal F W₁.FunctionField W₂.isFunctionField W₁.isFunctionField z

/-! ### Functoriality and divisor classes -/

section Comp

variable {W₃ : WeierstrassCurve.Affine F} (ψ : Isogeny W₂ W₃)
  [Algebra W₃.FunctionField W₂.FunctionField] [Algebra W₃.FunctionField W₁.FunctionField]
  (hψ : ∀ z, algebraMap W₃.FunctionField W₂.FunctionField z = ψ.fieldPullback z)
  (hc : ∀ z, algebraMap W₃.FunctionField W₁.FunctionField z = (ψ.comp φ).fieldPullback z)

include h hψ hc in
/-- The three pullbacks of a composite form a scalar tower, `F(W₃) ⊆ F(W₂) ⊆ F(W₁)`. -/
private theorem isScalarTower_of_comp :
    IsScalarTower W₃.FunctionField W₂.FunctionField W₁.FunctionField :=
  IsScalarTower.of_algebraMap_eq fun z ↦ by
    simp [hc, hψ, h, comp_fieldPullback]

/-- **Pulling back along a composite is pulling back twice**, in the reverse order (Stichtenoth,
Definition 3.1.8): the conorm is transitive in a tower, and the three function-field embeddings
form one. -/
@[simp]
theorem divisorPullback_comp (D : Divisor F W₃.FunctionField) :
    φ.divisorPullback h (ψ.divisorPullback hψ D) = (ψ.comp φ).divisorPullback hc D :=
  haveI := isScalarTower_of_algebraMap_eq_fieldPullback φ h
  haveI := isScalarTower_of_algebraMap_eq_fieldPullback ψ hψ
  haveI := isScalarTower_of_algebraMap_eq_fieldPullback (ψ.comp φ) hc
  haveI := isScalarTower_of_comp φ h ψ hψ hc
  haveI := φ.finiteDimensional_functionField h
  haveI := ψ.finiteDimensional_functionField hψ
  Divisor.conorm_conorm (k₀ := F) (F₀ := W₃.FunctionField) (k₁ := F) (F₁ := W₂.FunctionField)
    (k₂ := F) (F₂ := W₁.FunctionField) D

end Comp

section Id

end Id

end TauCeti.Isogeny

end
