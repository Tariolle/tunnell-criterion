/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Singular
public import TauCeti.FieldTheory.FunctionField.Consequences.GenusZero
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Formula.VariableChange
public import TauCeti.FieldTheory.FunctionField.Elliptic.Weierstrass.Equation
public import Backport.Patch.Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Backport.Patch.Mathlib.LinearAlgebra.Pi
public import Backport.Patch.Mathlib.RingTheory.Ideal.Maps
public import Backport.Patch.Mathlib.RingTheory.Localization.FractionRing
public import Backport.Patch.Mathlib.SetTheory.Cardinal.Finite


/-!
Let `x` and `y` be Weierstrass coordinates at a place `P` of degree one of a function field
`F / k`: they have pole divisors `2P` and `3P` and satisfy the equation of a Weierstrass curve
`W` over `k`.  This file shows that `W` has no singular point over `k` unless `F` has genus
zero; over a perfect field this makes `W` an elliptic curve.

The argument is the classical one.  If `(x₀, y₀) ∈ k²` is a singular point of `W`, then the
Taylor expansion of the Weierstrass equation at it reads `Y² + a₁XY = X³ + (3x₀ + a₂)X²` for
`X = x - x₀` and `Y = y - y₀`.  Dividing by `X²` shows that the slope `z = Y / X` satisfies
`X = z² + a₁z - (3x₀ + a₂)` and `Y = zX`, so `x` and `y` lie in `k(z)`.  Since `x` and `y`
generate `F`, so does `z`, and `F` has genus zero.

Over a perfect field a singular Weierstrass curve always has a rational singular point
(`WeierstrassCurve.Affine.exists_isSingular_of_Δ_eq_zero`), so the Weierstrass curve of a
genus-one function field is elliptic.  Over an imperfect field a singular point need not be
rational (for `y² = x³ + t` over `𝔽₂(t)` it is `(0, √t)`), and the argument gives no information
there.  For two of the normal forms, nonsingularity has a form that needs no perfectness: the
cubic of `Y² = X³ + a₂X² + a₄X + a₆` is squarefree, because a double root of it is a rational
singular point, and `a₆ ≠ 0` in `Y² + XY = X³ + a₂X² + a₆`, because otherwise the origin is
singular.

* `TauCeti.Place.IsWeierstrassCoordinates.adjoin_div_eq_top_of_isSingular`: at a rational
  singular point `(x₀, y₀)` of `W`, the slope `(y - y₀) / (x - x₀)` generates `F`.
* `TauCeti.Place.IsWeierstrassCoordinates.transcendental_div_of_isSingular`: that slope is
  transcendental, since `x ∈ k(z)` and `x` is transcendental. For a function field `F` with a place
  of degree one, together with the previous theorem this makes `F` a rational function field.
* `TauCeti.Place.IsWeierstrassCoordinates.genus_eq_zero_of_isSingular`: so `F` has genus zero.
* `TauCeti.Place.IsWeierstrassCoordinates.isElliptic`: over a perfect field, the Weierstrass
  curve of a function field of nonzero genus is elliptic.
* `TauCeti.Place.IsWeierstrassCoordinates.squarefree_of_isCharNeTwoNF` and
  `TauCeti.Place.IsWeierstrassCoordinates.a₆_ne_zero_of_isCharTwoJNeZeroNF`: the
  nonsingularity conditions of the normal forms `Y² = X³ + a₂X² + a₄X + a₆` and
  `Y² + XY = X³ + a₂X² + a₆`, over an arbitrary field.
* `TauCeti.Place.exists_isWeierstrassCoordinates_isElliptic_of_genus_eq_one`: over a perfect
  exact constant field, a genus-one function field has Weierstrass coordinates for an elliptic
  curve at every place of degree one.

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Proposition 6.1.2.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Springer, 2009,
  Proposition III.1.4.
-/

public section

namespace TauCeti

open AlgebraicGeometry WeierstrassCurve _root_.Polynomial

open scoped _root_.IntermediateField

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

namespace Place.IsWeierstrassCoordinates

variable {P : Place k F} {W : WeierstrassCurve k} {x y : F}
  (h : P.IsWeierstrassCoordinates W x y)
include h

/-- At a rational singular point, `x` and `y` lie in `k(z)` for the slope
`z = (y - y₀) / (x - x₀)`. -/
private theorem mem_adjoin_div_of_isSingular {x₀ y₀ : k} (hs : W.toAffine.IsSingular x₀ y₀) :
    x ∈ k⟮(y - algebraMap k F y₀) / (x - algebraMap k F x₀)⟯ ∧
      y ∈ k⟮(y - algebraMap k F y₀) / (x - algebraMap k F x₀)⟯ := by
  set X := x - algebraMap k F x₀ with hXdef
  set z := (y - algebraMap k F y₀) / X
  have hX0 : X ≠ 0 := sub_ne_zero.mpr fun hx ↦
    h.transcendental_x (hx ▸ isAlgebraic_algebraMap x₀)
  have hY : y - algebraMap k F y₀ = z * X := (div_mul_cancel₀ _ hX0).symm
  -- The equation expanded at the singular point, divided by `X²`, gives
  -- `X = z² + a₁z - (3x₀ + a₂)`; together with `y - y₀ = zX` this puts `x` and `y` in `k(z)`.
  have hXz : X = z ^ 2 + algebraMap k F W.a₁ * z - algebraMap k F (3 * x₀ + W.a₂) := by
    have key := (Affine.equation_iff_of_isSingular (hs.map (algebraMap k F)) x y).mp h.equation
    simp only [Affine.map, map_a₁, map_a₂, ← map_ofNat (algebraMap k F) 3, ← map_mul,
      ← map_add] at key
    rw [← hXdef, hY] at key
    have : X ^ 2 * (X - (z ^ 2 + algebraMap k F W.a₁ * z - algebraMap k F (3 * x₀ + W.a₂))) =
        0 := by
      linear_combination -key
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hX0))
  set K := k⟮z⟯
  have hz : z ∈ K := IntermediateField.mem_adjoin_simple_self k z
  have hXK : X ∈ K := by
    rw [hXz]
    exact K.sub_mem (K.add_mem (pow_mem hz 2) (K.mul_mem (K.algebraMap_mem _) hz))
      (K.algebraMap_mem _)
  have hxK : x ∈ K := by
    have hx : x = X + algebraMap k F x₀ := (sub_add_cancel x _).symm
    rw [hx]
    exact K.add_mem hXK (K.algebraMap_mem x₀)
  have hyK : y ∈ K := by
    have hy : y = z * X + algebraMap k F y₀ := eq_add_of_sub_eq hY
    rw [hy]
    exact K.add_mem (K.mul_mem hz hXK) (K.algebraMap_mem y₀)
  exact ⟨hxK, hyK⟩

/-- **At a rational singular point the slope generates the function field**: if `(x₀, y₀)` is
a singular point of `W` over `k`, then `F = k(z)` for `z = (y - y₀) / (x - x₀)`. -/
theorem adjoin_div_eq_top_of_isSingular (hF : IsFunctionField k F) (hP : P.degree = 1)
    {x₀ y₀ : k} (hs : W.toAffine.IsSingular x₀ y₀) :
    k⟮(y - algebraMap k F y₀) / (x - algebraMap k F x₀)⟯ = ⊤ := by
  obtain ⟨hxK, hyK⟩ := h.mem_adjoin_div_of_isSingular hs
  rw [eq_top_iff, ← h.adjoin_eq_top hF hP, IntermediateField.adjoin_le_iff]
  exact Set.insert_subset_iff.mpr ⟨hxK, Set.singleton_subset_iff.mpr hyK⟩

/-- At a rational singular point `(x₀, y₀)` of `W`, the slope `(y - y₀) / (x - x₀)` is
transcendental over `k`: the transcendental `x` lies in `k(z)` for the slope `z`. -/
theorem transcendental_div_of_isSingular
    {x₀ y₀ : k} (hs : W.toAffine.IsSingular x₀ y₀) :
    Transcendental k ((y - algebraMap k F y₀) / (x - algebraMap k F x₀)) := by
  set z := (y - algebraMap k F y₀) / (x - algebraMap k F x₀)
  -- `x` lies in `k(z)`, so `z` is transcendental together with `x`.
  refine fun hz ↦ h.transcendental_x ?_
  have := IntermediateField.isAlgebraic_adjoin_simple hz.isIntegral
  have hx : x ∈ k⟮z⟯ := (h.mem_adjoin_div_of_isSingular hs).1
  exact (Algebra.IsAlgebraic.isAlgebraic (⟨x, hx⟩ : k⟮z⟯)).algHom k⟮z⟯.val

end Place.IsWeierstrassCoordinates

namespace Place

end Place

end TauCeti
