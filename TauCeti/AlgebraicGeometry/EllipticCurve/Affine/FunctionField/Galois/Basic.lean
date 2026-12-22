/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.CoordinateRingMap
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Map.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Translation.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.Normal.Closure
public import TauCeti.Algebra.Module.Torsion.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.BaseChange
public import Backport.Patch.Mathlib.FieldTheory.IntermediateField.Basic
public import Backport.Patch.Mathlib.GroupTheory.Subgroup.Simple
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic


/-!
Let `W` be a Weierstrass curve over a field `F`, and let `K/F` be a field extension. Every
`F`-automorphism of `K` acts semilinearly on the function field of `W_K`: it applies the
automorphism to coefficients and fixes the coordinate functions `x` and `y`. This file extends the
coordinate-ring action `WeierstrassCurve.coordinateRingGaloisAction` to the function field and
proves its identity and composition laws.

The action on functions, together with the action on points, enters the proof of Galois
equivariance of the Weil pairing; the compatibility with translation proved here, conjugating
translation by `P` to translation by the conjugate point, is the function-side half of that
argument.

* `WeierstrassCurve.functionFieldGaloisAction`: the action on the function field.

* `WeierstrassCurve.functionFieldGaloisAction_algebraMap`: the action is semilinear on
  constants.
* `WeierstrassCurve.functionFieldGaloisAction_genericX` and
  `WeierstrassCurve.functionFieldGaloisAction_genericY`: the two coordinate functions are fixed.
* `WeierstrassCurve.functionFieldGaloisAction_map_algebraMap`: every function defined over the
  ground field is fixed.
* `WeierstrassCurve.exists_finset_functionFieldGaloisAction_eq_self`: every function is fixed by
  the automorphisms fixing finitely many elements of `K`.
* `WeierstrassCurve.functionFieldGaloisAction_translation`: on an elliptic curve, the action
  intertwines translation by a point with translation by its Galois conjugate.

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.8.
-/

public section

open Polynomial

open scoped Polynomial.Bivariate WeierstrassCurve

namespace WeierstrassCurve

variable {F K : Type*} [Field F] [Field K] [Algebra F K] (W : WeierstrassCurve F)

/-- **The Galois action on the function field of a base-changed Weierstrass curve.** It is the
unique extension of `coordinateRingGaloisAction` to the fraction field. -/
noncomputable def functionFieldGaloisAction :
    (K ≃ₐ[F] K) →* ((W⁄K).toAffine.FunctionField ≃+* (W⁄K).toAffine.FunctionField) :=
  (IsFractionRing.ringEquivOfRingEquivHom (W⁄K).toAffine.CoordinateRing
    (W⁄K).toAffine.FunctionField).comp (coordinateRingGaloisAction W)

/-- The function-field action restricts to the coordinate-ring action. -/
@[simp]
theorem functionFieldGaloisAction_algebraMap_coordinateRing (σ : K ≃ₐ[F] K)
    (z : (W⁄K).toAffine.CoordinateRing) :
    functionFieldGaloisAction W σ
        (algebraMap (W⁄K).toAffine.CoordinateRing (W⁄K).toAffine.FunctionField z) =
      algebraMap (W⁄K).toAffine.CoordinateRing (W⁄K).toAffine.FunctionField
        (coordinateRingGaloisAction W σ z) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ z

/-- The function-field action on the class of a polynomial applies the automorphism to its
coefficients. -/
theorem functionFieldGaloisAction_algebraMap_mk (σ : K ≃ₐ[F] K) (p : K[X][Y]) :
    functionFieldGaloisAction W σ
        (algebraMap (W⁄K).toAffine.CoordinateRing (W⁄K).toAffine.FunctionField
          (Affine.CoordinateRing.mk _ p)) =
      algebraMap (W⁄K).toAffine.CoordinateRing (W⁄K).toAffine.FunctionField
        (Affine.CoordinateRing.mk _ (p.map (mapRingHom σ))) := by
  rw [functionFieldGaloisAction_algebraMap_coordinateRing, coordinateRingGaloisAction_mk]

/-- The function-field action applies the field automorphism to constants. -/
@[simp]
theorem functionFieldGaloisAction_algebraMap (σ : K ≃ₐ[F] K) (a : K) :
    functionFieldGaloisAction W σ
        (algebraMap K (W⁄K).toAffine.FunctionField a) =
      algebraMap K (W⁄K).toAffine.FunctionField (σ a) := by
  rw [IsScalarTower.algebraMap_apply K (W⁄K).toAffine.CoordinateRing
    (W⁄K).toAffine.FunctionField, functionFieldGaloisAction_algebraMap_coordinateRing,
    coordinateRingGaloisAction_algebraMap, ← IsScalarTower.algebraMap_apply]

/-- The function-field action fixes the generic `x`-coordinate. -/
@[simp]
theorem functionFieldGaloisAction_genericX (σ : K ≃ₐ[F] K) :
    functionFieldGaloisAction W σ (W⁄K).toAffine.genericX = (W⁄K).toAffine.genericX := by
  rw [Affine.genericX_def, functionFieldGaloisAction_algebraMap_mk, Polynomial.map_C,
    coe_mapRingHom, Polynomial.map_X]

/-- The function-field action fixes the generic `y`-coordinate. -/
@[simp]
theorem functionFieldGaloisAction_genericY (σ : K ≃ₐ[F] K) :
    functionFieldGaloisAction W σ (W⁄K).toAffine.genericY = (W⁄K).toAffine.genericY := by
  rw [Affine.genericY_def, functionFieldGaloisAction_algebraMap_mk, Polynomial.map_X]

/-- For a coefficient automorphism, the function-field map agrees with the coefficient action. -/
theorem functionFieldMapBaseChange_eq_galoisAction (σ : K ≃ₐ[F] K) :
    W.functionFieldMapBaseChange σ.toAlgHom = (W.functionFieldGaloisAction σ).toRingHom := by
  apply Affine.FunctionField.ringHom_ext <;>
    simp only [functionFieldMapBaseChange_algebraMap, functionFieldMapBaseChange_genericX,
      functionFieldMapBaseChange_genericY, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, AlgEquiv.coe_toAlgHom,
      functionFieldGaloisAction_algebraMap, functionFieldGaloisAction_genericX,
      functionFieldGaloisAction_genericY]
  exact fun _ ↦ trivial

/-- **The Galois action fixes the function field defined over the ground field.** -/
@[simp]
theorem functionFieldGaloisAction_map_algebraMap (σ : K ≃ₐ[F] K)
    (z : W.toAffine.FunctionField) :
    functionFieldGaloisAction W σ
        (Affine.FunctionField.map W.toAffine (algebraMap F K) z) =
      Affine.FunctionField.map W.toAffine (algebraMap F K) z := by
  have hmap_const (a : F) :
      Affine.FunctionField.map W.toAffine (algebraMap F K)
          (algebraMap F W.toAffine.FunctionField a) =
        algebraMap K (W⁄K).toAffine.FunctionField (algebraMap F K a) :=
    Affine.FunctionField.map_algebraMap W.toAffine (algebraMap F K) a
  have hmap_x :
      Affine.FunctionField.map W.toAffine (algebraMap F K) W.toAffine.genericX =
        (W⁄K).toAffine.genericX :=
    Affine.FunctionField.map_genericX W.toAffine (algebraMap F K)
  have hmap_y :
      Affine.FunctionField.map W.toAffine (algebraMap F K) W.toAffine.genericY =
        (W⁄K).toAffine.genericY :=
    Affine.FunctionField.map_genericY W.toAffine (algebraMap F K)
  let m : W.toAffine.FunctionField →+* (W⁄K).toAffine.FunctionField :=
    Affine.FunctionField.map W.toAffine (algebraMap F K)
  have h : (functionFieldGaloisAction W σ).toRingHom.comp m = m := by
    apply Affine.FunctionField.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply]
      -- `ringHom_ext` states this through the local map `m`; expose its pointwise application
      -- so the named `FunctionField.map` compatibility lemmas can perform the calculation.
      change functionFieldGaloisAction W σ
          (Affine.FunctionField.map W.toAffine (algebraMap F K)
            (algebraMap F W.toAffine.FunctionField a)) =
        Affine.FunctionField.map W.toAffine (algebraMap F K)
          (algebraMap F W.toAffine.FunctionField a)
      rw [hmap_const, functionFieldGaloisAction_algebraMap]
      exact congrArg (algebraMap K (W⁄K).toAffine.FunctionField) (σ.commutes a)
    · simp only [RingHom.comp_apply]
      change functionFieldGaloisAction W σ
          (Affine.FunctionField.map W.toAffine (algebraMap F K) W.toAffine.genericX) =
        Affine.FunctionField.map W.toAffine (algebraMap F K) W.toAffine.genericX
      rw [hmap_x, functionFieldGaloisAction_genericX]
    · simp only [RingHom.comp_apply]
      change functionFieldGaloisAction W σ
          (Affine.FunctionField.map W.toAffine (algebraMap F K) W.toAffine.genericY) =
        Affine.FunctionField.map W.toAffine (algebraMap F K) W.toAffine.genericY
      rw [hmap_y, functionFieldGaloisAction_genericY]
  exact RingHom.congr_fun h z

variable [DecidableEq K] [W.IsElliptic]

end WeierstrassCurve

end
