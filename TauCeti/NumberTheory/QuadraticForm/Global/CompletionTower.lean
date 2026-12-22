/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
public import TauCeti.NumberTheory.NumberField.LocalGlobal.Completion
public import TauCeti.NumberTheory.QuadraticForm.Global.Predicates


/-!
For an extension of number fields `L/K` and finite places `w` above `v`, localization commutes
with scalar extension from `K` to `L`.  The comparison uses the canonical completion map
`K_v → L_w`, and identifies both iterated tensor-product spaces with `L_w ⊗[K] V`.

At a real place `w` of `L`, the restriction of `w` to `K` is again real and its embedding is the
restriction of the embedding of `w`, so the localization at `w` of the scalar extension to `L` is
isometric to the localization of the original form at the restricted place.

This compatibility is the bridge needed to transfer local properties of a quadratic form over
`K` to the completions of a field extension.  In particular, it allows an isotropic vector over
`K_v` to be extended to every `L_w` above it, so a form which is isotropic at every finite and
real place of `K` stays so at every finite and real place of `L`.

* `QuadraticForm.atFinitePlaceBaseChange`: the finite-place comparison `(Q_L)_w ≃ (Q_v)_{L_w}`.
* `QuadraticForm.atRealPlaceBaseChange`: the real-place comparison `(Q_L)_w ≃ Q_{w|K}`.
* `QuadraticForm.IsLocallyIsotropic.baseChange`: local isotropy survives scalar extension to
  a finite extension of number fields.

* [J. Neukirch, *Algebraic Number Theory*][Neukirch1992], Chapter II, §6.
-/

public section
noncomputable section

open IsDedekindDomain NumberField NumberField.InfinitePlace
open scoped AdicCompletionExtension TensorProduct

universe uK uL uV

namespace QuadraticForm

variable {K : Type uK} [Field K] [NumberField K]
variable {L : Type uL} [Field L] [NumberField L] [Algebra K L]
variable {V : Type uV} [AddCommGroup V] [Module K V]

/-- Localization after extending a quadratic form from `K` to `L` is canonically isometric to
extending its localization along the completion map `K_v → L_w`. -/
def atFinitePlaceBaseChange (Q : _root_.QuadraticForm K V)
    (v : HeightOneSpectrum (NumberField.RingOfIntegers K))
    (w : HeightOneSpectrum (NumberField.RingOfIntegers L))
    [w.asIdeal.LiesOver v.asIdeal] :
    letI : Invertible (2 : v.adicCompletion K) :=
      (Invertible.map (algebraMap K (v.adicCompletion K)) 2).copy 2 (map_ofNat _ _).symm
    (atFinitePlace (Q.baseChange L) w).IsometryEquiv
      ((atFinitePlace Q v).baseChange (w.adicCompletion L)) := by
  letI : Invertible (2 : L) :=
    (Invertible.map (algebraMap K L) 2).copy 2 (map_ofNat _ _).symm
  letI : Invertible (2 : v.adicCompletion K) :=
    (Invertible.map (algebraMap K (v.adicCompletion K)) 2).copy 2 (map_ofNat _ _).symm
  let e := (baseChangeBaseChange (A := L) (B := w.adicCompletion L) Q).symm.trans
    (baseChangeBaseChange (A := v.adicCompletion K) (B := w.adicCompletion L) Q)
  exact
    { toLinearEquiv := e.toLinearEquiv
      map_app' := fun x ↦ by
        have hQ : atFinitePlace (Q.baseChange L) w =
            (Q.baseChange L).baseChange (w.adicCompletion L) := by
          rw [atFinitePlace_def]
          apply _root_.baseChange_ext
          intro y
          simp [Algebra.smul_def]
        rw [hQ, atFinitePlace_def]
        exact e.map_app x }

omit [NumberField L] in
/-- Localization at a real place `w` after extending a quadratic form from `K` to `L` is
canonically isometric to the localization at the restriction of `w` to `K`. -/
def atRealPlaceBaseChange (Q : _root_.QuadraticForm K V)
    (w : {w : InfinitePlace L // w.IsReal}) :
    (atRealPlace (Q.baseChange L) w).IsometryEquiv
      (atRealPlace Q ⟨w.val.comap (algebraMap K L), w.property.comap _⟩) :=
  letI : Algebra K ℝ := (embedding_of_isReal (w.property.comap (algebraMap K L))).toAlgebra
  letI : Algebra L ℝ := (embedding_of_isReal w.property).toAlgebra
  haveI : IsScalarTower K L ℝ :=
    .of_algebraMap_eq' (embedding_of_isReal_comap (algebraMap K L) w.property)
  letI : Invertible (2 : L) :=
    (Invertible.map (algebraMap K L) 2).copy 2 (map_ofNat _ _).symm
  let e := (baseChangeBaseChange (A := L) (B := ℝ) Q).symm
  { toLinearEquiv := e.toLinearEquiv
    map_app' := fun x ↦ by
      have hQ : atRealPlace (Q.baseChange L) w = (Q.baseChange L).baseChange ℝ := by
        rw [atRealPlace_def]
        apply _root_.baseChange_ext
        intro y
        simp [Algebra.smul_def]
      rw [hQ, atRealPlace_def]
      exact e.map_app x }

/-- A quadratic form which is isotropic at every finite and real place of `K` stays isotropic at
every finite and real place of a finite extension `L` of `K`. -/
theorem IsLocallyIsotropic.baseChange {Q : _root_.QuadraticForm K V}
    (hQ : Q.IsLocallyIsotropic) : (Q.baseChange L).IsLocallyIsotropic := by
  obtain ⟨hfin, hreal⟩ := (isLocallyIsotropic_iff Q).mp hQ
  refine (isLocallyIsotropic_iff _).mpr ⟨fun w ↦ ?_, fun w ↦ ?_⟩
  · let v := w.under (NumberField.RingOfIntegers K)
    have : w.asIdeal.LiesOver v.asIdeal := by
      rw [HeightOneSpectrum.under_asIdeal]
      infer_instance
    let : Invertible (2 : v.adicCompletion K) :=
      (Invertible.map (algebraMap K (v.adicCompletion K)) 2).copy 2 (map_ofNat _ _).symm
    rw [QuadraticMap.Equivalent.anisotropic_iff ⟨atFinitePlaceBaseChange Q v w⟩]
    exact not_anisotropic_baseChange (hfin v)
  · rw [QuadraticMap.Equivalent.anisotropic_iff ⟨atRealPlaceBaseChange Q w⟩]
    exact hreal _

end QuadraticForm
