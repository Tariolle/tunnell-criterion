/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.BaseChange
public import TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.BaseChange
public import TauCeti.NumberTheory.NumberField.Global.Places.ScalarExtension


/-!
This file defines scalar extension of a quadratic form from a number field to its canonical
finite completions and to the real or complex field selected by an infinite place.  The
definitions use `QuadraticForm.baseChange`; in particular, their underlying spaces are genuine
tensor products over the global field rather than independently chosen local spaces.

The evaluation, nondegeneracy, isometry-transport, localization of diagonal forms, and
algebraic-compatibility lemmas make the local forms usable without unfolding the localization
definitions. They are the common input for local isotropy, representation, and invariant
comparisons over number fields. The class of the localization of a regular form at a real place
is the scalar extension of its class (`QuadraticForm.formClass_atRealPlace`).
On square classes of global units the place maps are computed by the localized units
`v.unitAtFinitePlace a` and `TauCeti.unitAtRealPlace w a`.

-/

public section
noncomputable section

open IsDedekindDomain NumberField NumberField.InfinitePlace
open scoped TensorProduct

universe u v v'

namespace IsDedekindDomain.HeightOneSpectrum

variable {K : Type u} [Field K]

/-- The map from global units to units in the completion at a finite place. -/
def unitAtFinitePlace [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    Kˣ →* (v.adicCompletion K)ˣ :=
  Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom

/-- The underlying value of a localized unit is its image under the canonical algebra map. -/
@[simp]
theorem unitAtFinitePlace_apply [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (a : Kˣ) :
    (unitAtFinitePlace v a : v.adicCompletion K) =
      algebraMap K (v.adicCompletion K) (a : K) := by
  rfl

/-- The image in `K_vˣ/(K_vˣ)²` of the square class of a global unit is the square class of its
localization. -/
theorem squareClass_unitAtFinitePlace [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (a : Kˣ) :
    TauCeti.squareClass (unitAtFinitePlace v a) =
      (algebraMap K (v.adicCompletion K)).squareClassMap (TauCeti.squareClass a) := by
  rw [RingHom.squareClassMap_apply]
  exact congrArg TauCeti.squareClass (Units.ext (by simp))

end IsDedekindDomain.HeightOneSpectrum

namespace TauCeti

variable {K : Type u} [Field K]

/-- The map from global units to real units induced by a real place. -/
def unitAtRealPlace (w : {w : InfinitePlace K // w.IsReal}) : Kˣ →* ℝˣ :=
  Units.map (embedding_of_isReal w.property).toMonoidHom

/-- The underlying value of a localized unit is its image under the real-place embedding. -/
@[simp]
theorem unitAtRealPlace_apply (w : {w : InfinitePlace K // w.IsReal}) (a : Kˣ) :
    (unitAtRealPlace w a : ℝ) = embedding_of_isReal w.property (a : K) := by
  rfl

end TauCeti

namespace QuadraticForm

variable {K : Type u} [Field K]
variable {V : Type v} [AddCommGroup V] [Module K V]

@[instance_reducible]
private noncomputable def invertibleTwoOfInfinitePlace (w : InfinitePlace K) :
    Invertible (2 : K) := by
  letI : CharZero K := RingHom.charZero w.embedding
  exact invertibleOfNonzero two_ne_zero

/-- The localization of a quadratic form at a finite place of a number field. -/
def atFinitePlace [NumberField K] (Q : _root_.QuadraticForm K V)
    (v : HeightOneSpectrum (𝓞 K)) :
    _root_.QuadraticForm (v.adicCompletion K) (v.FiniteScalarExtension (V := V)) :=
  Q.baseChange (v.adicCompletion K)

/-- The localization of a quadratic form at a real place of a number field. -/
def atRealPlace (Q : _root_.QuadraticForm K V)
    (w : {w : InfinitePlace K // w.IsReal}) :
    _root_.QuadraticForm ℝ (TauCeti.RealScalarExtension (V := V) w) := by
  let : Invertible (2 : K) := invertibleTwoOfInfinitePlace w
  letI : Algebra K ℝ := (embedding_of_isReal w.property).toAlgebra
  exact Q.baseChange ℝ

/-- Finite localization is base change along the canonical map to the completion. -/
theorem atFinitePlace_def [NumberField K] (Q : _root_.QuadraticForm K V)
    (v : HeightOneSpectrum (𝓞 K)) :
    atFinitePlace Q v = Q.baseChange (v.adicCompletion K) := by
  apply _root_.baseChange_ext
  intro x
  simp [atFinitePlace]

/-- Real localization is base change along the embedding belonging to the real place. -/
theorem atRealPlace_def (Q : _root_.QuadraticForm K V)
    (w : {w : InfinitePlace K // w.IsReal}) :
    let _ : Invertible (2 : K) := by
      letI : CharZero K := RingHom.charZero w.val.embedding
      exact invertibleOfNonzero two_ne_zero
    let _ : Algebra K ℝ := (embedding_of_isReal w.property).toAlgebra
    atRealPlace Q w = Q.baseChange ℝ := by
  rfl

/-- A nondegenerate quadratic form stays nondegenerate at every finite place. -/
theorem Nondegenerate.atFinitePlace [NumberField K]
    {Q : _root_.QuadraticForm K V} (hQ : Q.Nondegenerate) (v : HeightOneSpectrum (𝓞 K)) :
    (Q.atFinitePlace v).Nondegenerate := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  rw [atFinitePlace_def]
  exact _root_.QuadraticForm.Nondegenerate.baseChange hQ

/-- A nondegenerate quadratic form stays nondegenerate at every real place. -/
theorem Nondegenerate.atRealPlace
    {Q : _root_.QuadraticForm K V} (hQ : Q.Nondegenerate) (w : {w : InfinitePlace K // w.IsReal}) :
    (Q.atRealPlace w).Nondegenerate := by
  let : CharZero K := RingHom.charZero w.val.embedding
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  let : Algebra K ℝ := (embedding_of_isReal w.property).toAlgebra
  rw [atRealPlace_def]
  exact _root_.QuadraticForm.Nondegenerate.baseChange hQ

/-- A global isometry of quadratic forms localizes to an isometry at every finite place. -/
theorem _root_.QuadraticMap.Equivalent.atFinitePlace [NumberField K]
    {W : Type v'} [AddCommGroup W] [Module K W]
    {Q : _root_.QuadraticForm K V} {R : _root_.QuadraticForm K W} (h : Q.Equivalent R)
    (v : HeightOneSpectrum (𝓞 K)) :
    (Q.atFinitePlace v).Equivalent (R.atFinitePlace v) := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  simpa only [atFinitePlace_def] using h.baseChange (v.adicCompletion K)

/-- A global isometry of quadratic forms localizes to an isometry at every real place. -/
theorem _root_.QuadraticMap.Equivalent.atRealPlace {W : Type v'} [AddCommGroup W] [Module K W]
    {Q : _root_.QuadraticForm K V} {R : _root_.QuadraticForm K W} (h : Q.Equivalent R)
    (w : {w : InfinitePlace K // w.IsReal}) :
    (Q.atRealPlace w).Equivalent (R.atRealPlace w) := by
  let : CharZero K := RingHom.charZero w.val.embedding
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  let : Algebra K ℝ := (embedding_of_isReal w.property).toAlgebra
  simpa only [atRealPlace_def] using h.baseChange ℝ

section Diagonal

variable {ι : Type*} [Fintype ι]

/-- A diagonal form localized at a finite place is canonically isometric to the diagonal form
whose coefficients are mapped into the completion. -/
def atFinitePlaceWeightedSumSquares [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (a : ι → K) :
    (atFinitePlace (QuadraticMap.weightedSumSquares K a) v).IsometryEquiv
      (QuadraticMap.weightedSumSquares (v.adicCompletion K) fun i =>
        algebraMap K (v.adicCompletion K) (a i)) := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  let e := baseChangeWeightedSumSquares (A := v.adicCompletion K) a
  refine { toLinearEquiv := e, map_app' := ?_ }
  intro x
  simpa only [atFinitePlace] using e.map_app' x

/-- A diagonal form localized at a real place is canonically isometric to the diagonal form
whose coefficients are evaluated at the place's real embedding. -/
def atRealPlaceWeightedSumSquares (w : {w : InfinitePlace K // w.IsReal}) (a : ι → K) :
    (atRealPlace (QuadraticMap.weightedSumSquares K a) w).IsometryEquiv
      (QuadraticMap.weightedSumSquares ℝ fun i => embedding_of_isReal w.property (a i)) := by
  let : Invertible (2 : K) := invertibleTwoOfInfinitePlace w
  let : Algebra K ℝ := (embedding_of_isReal w.property).toAlgebra
  let e := baseChangeWeightedSumSquares (A := ℝ) a
  refine { toLinearEquiv := e, map_app' := ?_ }
  intro x
  simpa only [atRealPlace, RingHom.algebraMap_toAlgebra] using e.map_app' x

end Diagonal

section Evaluation

variable (Q : _root_.QuadraticForm K V)

/-- A finite localization evaluates on a pure tensor by applying the completion map to the
coefficient of the original form. -/
@[simp]
theorem atFinitePlace_tmul [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (a : v.adicCompletion K) (x : V) :
    atFinitePlace Q v (a ⊗ₜ x) = algebraMap K (v.adicCompletion K) (Q x) * a ^ 2 := by
  simp [atFinitePlace, Algebra.smul_def, pow_two, mul_comm]

/-- A real localization evaluates on a pure tensor by applying the real embedding to the
coefficient of the original form. -/
@[simp]
theorem atRealPlace_tmul (w : {w : InfinitePlace K // w.IsReal}) (a : ℝ) (x : V) :
    let _ : Algebra K ℝ := (embedding_of_isReal w.property).toAlgebra
    atRealPlace Q w (a ⊗ₜ x) = embedding_of_isReal w.property (Q x) * a ^ 2 := by
  let : Invertible (2 : K) := invertibleTwoOfInfinitePlace w
  let : Algebra K ℝ := (embedding_of_isReal w.property).toAlgebra
  simp [atRealPlace, Algebra.smul_def, RingHom.algebraMap_toAlgebra, pow_two, mul_comm]

end Evaluation

end QuadraticForm
