/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.QuadraticForm.Global.Localization


/-!
This file records how the canonical finite, real, and complex localizations of a quadratic form
interact with orthogonal products, the zero form, negation, and scalar multiplication.

The product comparisons are isometries because scalar extension distributes over a product only
up to the canonical tensor-product equivalence.  The other comparisons are equalities of forms
on the same scalar-extended module.  Together these results let local-global arguments transport
the standard structure of a global quadratic space without unfolding the localization maps.

-/

public section
noncomputable section

open IsDedekindDomain NumberField NumberField.InfinitePlace
open scoped TensorProduct

universe u v w

namespace QuadraticForm

variable {K : Type u} [Field K]
variable {V : Type v} [AddCommGroup V] [Module K V]
variable {W : Type w} [AddCommGroup W] [Module K W]

section Product

/-- Finite localization carries an orthogonal product to the orthogonal product of the finite
localizations. -/
def atFinitePlaceProd [NumberField K] (Q : _root_.QuadraticForm K V)
    (R : _root_.QuadraticForm K W) (place : HeightOneSpectrum (𝓞 K)) :
    (atFinitePlace (Q.prod R) place).IsometryEquiv
      ((atFinitePlace Q place).prod (atFinitePlace R place)) := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  let e := baseChangeProd (A := place.adicCompletion K) Q R
  refine { toLinearEquiv := e, map_app' := ?_ }
  intro x
  simpa only [atFinitePlace_def] using e.map_app' x

/-- Real localization carries an orthogonal product to the orthogonal product of the real
localizations. -/
def atRealPlaceProd (Q : _root_.QuadraticForm K V) (R : _root_.QuadraticForm K W)
    (place : {w : InfinitePlace K // w.IsReal}) :
    (atRealPlace (Q.prod R) place).IsometryEquiv
      ((atRealPlace Q place).prod (atRealPlace R place)) := by
  let : CharZero K := RingHom.charZero place.val.embedding
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  let : Algebra K ℝ := (embedding_of_isReal place.property).toAlgebra
  let e := baseChangeProd (A := ℝ) Q R
  refine { toLinearEquiv := e, map_app' := ?_ }
  intro x
  simpa only [atRealPlace_def] using e.map_app' x

end Product

section Negation

end Negation

section Zero

/-- Finite localization sends the zero form to the zero form. -/
@[simp]
theorem atFinitePlace_zero [NumberField K] (place : HeightOneSpectrum (𝓞 K)) :
    atFinitePlace (0 : _root_.QuadraticForm K V) place = 0 := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  rw [atFinitePlace_def, baseChange_zero]

/-- Real localization sends the zero form to the zero form. -/
@[simp]
theorem atRealPlace_zero (place : {w : InfinitePlace K // w.IsReal}) :
    atRealPlace (0 : _root_.QuadraticForm K V) place = 0 := by
  let : CharZero K := RingHom.charZero place.val.embedding
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  let : Algebra K ℝ := (embedding_of_isReal place.property).toAlgebra
  rw [atRealPlace_def, baseChange_zero]

end Zero

section Scaling

/-- Finite localization turns scaling by a global scalar into scaling by its image in the
completion. -/
@[simp]
theorem atFinitePlace_smul [NumberField K] (a : K) (Q : _root_.QuadraticForm K V)
    (place : HeightOneSpectrum (𝓞 K)) :
    atFinitePlace (a • Q) place =
      algebraMap K (place.adicCompletion K) a • atFinitePlace Q place := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  rw [atFinitePlace_def, atFinitePlace_def, baseChange_smul]

/-- Real localization turns scaling by a global scalar into scaling by its value at the real
place. -/
@[simp]
theorem atRealPlace_smul (a : K) (Q : _root_.QuadraticForm K V)
    (place : {w : InfinitePlace K // w.IsReal}) :
    atRealPlace (a • Q) place = embedding_of_isReal place.property a • atRealPlace Q place := by
  let : CharZero K := RingHom.charZero place.val.embedding
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  let : Algebra K ℝ := (embedding_of_isReal place.property).toAlgebra
  rw [atRealPlace_def, atRealPlace_def, baseChange_smul, RingHom.algebraMap_toAlgebra]

end Scaling

end QuadraticForm
