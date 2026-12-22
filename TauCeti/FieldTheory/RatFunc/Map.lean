/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Backport.Patch.Mathlib.Algebra.Order.Group.Cyclic
public import Backport.Patch.Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Endomorphism
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Backport.Patch.Mathlib.RingTheory.FractionalIdeal.Basic
public import Backport.Patch.Mathlib.RingTheory.Int.Basic
public import Backport.Patch.Mathlib.RingTheory.Localization.NumDen
public import Backport.Patch.Mathlib.RingTheory.Trace.Basic
public import Backport.Patch.Mathlib.RingTheory.Valuation.ValuativeRel.Basic
public import Backport.Patch.Mathlib.Topology.UniformSpace.Equiv


/-!
A field isomorphism `σ : K ≃+* L` induces the isomorphism `K(X) ≃+* L(X)` applying `σ` to the
coefficients and fixing the variable `X`: the map of fraction fields induced by
`Polynomial.mapEquiv σ`. It is the field-isomorphism counterpart of Mathlib's
`RatFunc.mapRingHom`, and is how an automorphism of the constants, such as an element of an
absolute Galois group, acts on the rational function field.

* `TauCeti.RatFunc.mapRingEquiv`: the coefficient map `K(X) ≃+* L(X)` of `σ : K ≃+* L`.
* `TauCeti.ratFuncMapRingHom`: the coefficient map `K(X) →+* L(X)` along `[Algebra K L]`.

* `TauCeti.RatFunc.mapRingEquiv_X` and `TauCeti.RatFunc.mapRingEquiv_C`: it fixes `X` and acts
  on the constants by `σ`.
* `TauCeti.RatFunc.coe_mapRingEquiv`: as a function it is `RatFunc.mapRingHom` of
  `Polynomial.mapRingHom σ`.
* `TauCeti.RatFunc.mapRingEquiv_refl`, `TauCeti.RatFunc.mapRingEquiv_symm` and
  `TauCeti.RatFunc.mapRingEquiv_trans`: it is functorial in `σ`.
* `TauCeti.apply_algebraMap_eq_of_mapRingEquiv` and `TauCeti.finrank_eq_of_mapRingEquiv`: an
  isomorphism `F ≃+* F'` of extensions carrying `K(X)` onto `L(X)` by the coefficient map of `σ`
  carries `K` onto `L` along `σ`, and the two extensions have the same degree.
* `TauCeti.algebraMap_ratFunc_algebraMap_polynomial` and `TauCeti.algebraMap_algebraMap_polynomial`:
  polynomial compatibility across compatible `RatFunc` towers.
* `TauCeti.ratFuncMapRingHom_eq_mapRingHom` identifies the canonical map with Mathlib’s
  fraction-field map on polynomials.
* `TauCeti.ratFuncMapRingHom_algebraMap`, `TauCeti.ratFuncMapRingHom_X`,
  `TauCeti.ratFuncMapRingHom_C`, and `TauCeti.algebraMap_ratFuncMapRingHom`: evaluation and tower
  compatibility of `TauCeti.ratFuncMapRingHom`.
* `TauCeti.algebraMap_ratFunc_apply_eq`: two `K`-algebra routes `K(X) → L(X) → Q` and
  `K(X) → F → Q` sharing the image of `X` agree on all of `K(X)`.
* `RatFunc.mapRingEquiv_algebraMap_ratFunc`: for such an algebra map from `K(X)` to `L(X)`, the
  coefficient map of an automorphism of `L` fixing the image of `K` fixes the image of `K(X)`.
* `RatFunc.mapRingHom_algebraMap`: Mathlib's `RatFunc.mapRingHom φ` restricts to `φ` on
  polynomials.
-/

public section

namespace TauCeti.RatFunc

open _root_.RatFunc
open scoped Polynomial

variable {K L M : Type*} [Field K] [Field L] [Field M]

/-- The isomorphism `K(X) ≃+* L(X)` induced by a field isomorphism `σ : K ≃+* L`, applying `σ` to
the coefficients and fixing `X`. -/
noncomputable def mapRingEquiv (σ : K ≃+* L) : RatFunc K ≃+* RatFunc L :=
  IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv σ)

variable (σ : K ≃+* L)

end TauCeti.RatFunc

namespace RatFunc

open TauCeti.RatFunc
open scoped Polynomial

/-- On polynomials, Mathlib's coefficient map `RatFunc.mapRingHom φ` is `φ`. -/
@[simp]
theorem mapRingHom_algebraMap {K R : Type*} [CommRing K] [IsDomain K] [CommRing R] [IsDomain R]
    (φ : K[X] →+* R[X]) (hφ : nonZeroDivisors K[X] ≤ (nonZeroDivisors R[X]).comap φ) (p : K[X]) :
    mapRingHom φ hφ (algebraMap K[X] (RatFunc K) p) = algebraMap R[X] (RatFunc R) (φ p) := by
  simpa [coe_mapRingHom_eq_coe_map] using map_apply_div φ hφ p 1

end RatFunc

namespace TauCeti

section Extension

variable {K L F F' : Type*} [Field K] [Field L] [Field F] [Field F']
  [Algebra (RatFunc K) F] [Algebra (RatFunc L) F']
  (σ : K ≃+* L) (τ : F ≃+* F')
  (hτ : ∀ x, τ (algebraMap (RatFunc K) F x) =
    algebraMap (RatFunc L) F' (RatFunc.mapRingEquiv σ x))

include hτ

end Extension

section Polynomial

open scoped Polynomial

/-- The coefficient homomorphism `K(X) →+* L(X)` induced by an extension of fields `[Algebra K L]`,
applying `algebraMap K L` to coefficients and fixing `X`. -/
noncomputable def ratFuncMapRingHom (K L : Type*) [Field K] [Field L] [Algebra K L] :
    _root_.RatFunc K →+* _root_.RatFunc L :=
  _root_.RatFunc.mapRingHom (Polynomial.mapRingHom (algebraMap K L))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ (algebraMap K L).injective))

/-- The canonical coefficient homomorphism of rational function fields is induced by the
polynomial coefficient homomorphism. -/
theorem ratFuncMapRingHom_eq_mapRingHom (K L : Type*) [Field K] [Field L] [Algebra K L] :
    ratFuncMapRingHom K L = _root_.RatFunc.mapRingHom (Polynomial.mapRingHom (algebraMap K L))
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
        (Polynomial.map_injective _ (algebraMap K L).injective)) := by
  rw [ratFuncMapRingHom]

/-- On polynomials, `TauCeti.ratFuncMapRingHom` applies `Polynomial.map (algebraMap K L)`. -/
@[simp]
theorem ratFuncMapRingHom_algebraMap (K L : Type*) [Field K] [Field L] [Algebra K L] (p : K[X]) :
    ratFuncMapRingHom K L (algebraMap K[X] (_root_.RatFunc K) p) =
      algebraMap L[X] (_root_.RatFunc L) (p.map (algebraMap K L)) := by
  simp [ratFuncMapRingHom]

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  [Algebra (_root_.RatFunc K) (_root_.RatFunc L)]
  [IsScalarTower K (_root_.RatFunc K) (_root_.RatFunc L)]

end Polynomial

end TauCeti

namespace RatFunc

open TauCeti.RatFunc
open scoped Polynomial

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [Algebra (RatFunc F) (RatFunc K)]
  [IsScalarTower F (RatFunc F) (RatFunc K)]

end RatFunc
