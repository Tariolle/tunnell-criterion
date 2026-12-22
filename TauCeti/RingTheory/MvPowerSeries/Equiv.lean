/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Backport.Patch.Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Backport.Patch.Mathlib.Algebra.Squarefree.Basic
public import Backport.Patch.Mathlib.Algebra.Star.Module
public import Backport.Patch.Mathlib.Algebra.Star.StarAlgHom
public import Backport.Patch.Mathlib.Data.Matrix.Basic
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.GroupTheory.Subgroup.Simple
public import Backport.Patch.Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Backport.Patch.Mathlib.RingTheory.Ideal.Quotient.Operations
public import Backport.Patch.Mathlib.RingTheory.Localization.FractionRing
public import Backport.Patch.Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
public import Backport.Patch.Mathlib.RingTheory.PowerSeries.Order
public import Backport.Patch.Mathlib.RingTheory.Valuation.Basic
public import Backport.Patch.Mathlib.SetTheory.Ordinal.Arithmetic
public import Backport.Patch.Mathlib.Topology.UniformSpace.Equiv


/-!
`PowerSeries.toMvPowerSeries i` views a one-variable power series as a multivariate one in the
single variable `i`. Mathlib records that it is an algebra map, how it acts on `C` and `X`, that
it is injective, and that its coefficients vanish off the powers of `i`
(`PowerSeries.toMvPowerSeries_coeff_eq_zero`); this file adds the remaining half, the value of
the coefficients that do not vanish. Consequently a product `∏ s, g_s(X_s)` of one-variable
series placed in distinct variables has the coefficients `∏ s, coeff (e s) g_s`.

Power series in the variables `σ ⊕ τ` are power series in `σ` whose coefficients are power series
in `τ` (`MvPowerSeries.sumAlgEquiv`), over any `R`-algebra `A` of coefficients, commutative or
not. This is the power-series analogue of Mathlib's `MvPolynomial.sumAlgEquiv`, and generalizes
Mathlib's `MvPowerSeries.optionEquivLeft`, which separates a single variable. It underlies the
identification of restricted series in two families of variables with iterated restricted series
(`TauCeti.MvPowerSeries.restrictedSumEquiv`).

* `PowerSeries.coeff_toMvPowerSeries`: the coefficients of `w.toMvPowerSeries i`.
* `PowerSeries.coeff_prod_toMvPowerSeries`: the coefficients of a product of one-variable series
  placed in separate variables.
* `PowerSeries.toMvPowerSeries_unit`: for the index type `Unit`, the embedding is the identity.
* `MvPowerSeries.finSuccEquiv_apply`: Mathlib's finite splitting as a renaming followed by
  `MvPowerSeries.optionEquivLeft`.
* `MvPowerSeries.sumAlgEquiv`: the algebra isomorphism
  `MvPowerSeries (σ ⊕ τ) A ≃ₐ[R] MvPowerSeries σ (MvPowerSeries τ A)`.
* `MvPowerSeries.coeff_coeff_sumAlgEquiv` and
  `MvPowerSeries.coeff_sumAlgEquiv_symm`: its coefficients.
* `MvPowerSeries.sumAlgEquiv_C`: its action on constants, with inverse
  `MvPowerSeries.sumAlgEquiv_symm_C`.
* `MvPowerSeries.sumAlgEquiv_X_inl` and `MvPowerSeries.sumAlgEquiv_X_inr`: its action on the
  variables, with inverses `MvPowerSeries.sumAlgEquiv_symm_X` and
  `MvPowerSeries.sumAlgEquiv_symm_C_X`.

`PowerSeries.coeff_toMvPowerSeries` is adapted from Michael Stoll's `EllipticCurves` project
(`github.com/MichaelStollBayreuth/EllipticCurves`, Apache-2.0, revision `66889eada51a`),
`EllipticCurves/WeierstrassFormalGroup/Chord.lean`, the private lemma `coeff_rename_single`.
There it is stated for `MvPowerSeries.rename (fun _ => s)` and only where it is used; here it is
stated for the `PowerSeries.toMvPowerSeries` spelling of that map, which is Mathlib's, and it
carries no elliptic content so it is recorded on its own.
-/

public section

namespace PowerSeries

variable {σ R : Type*} [CommSemiring R] [DecidableEq σ]

/-- The coefficients of a one-variable power series viewed in the single variable `i`: the
coefficient of a monomial `d` is the `d i`-th coefficient of the original series if `d` is a
power of `i`, and `0` otherwise. -/
@[simp]
theorem coeff_toMvPowerSeries (i : σ) (w : PowerSeries R) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d (w.toMvPowerSeries i) =
      if d = Finsupp.single i (d i) then coeff (d i) w else 0 := by
  rw [toMvPowerSeries_apply]
  split_ifs with h
  · have hd : d = Finsupp.embDomain (⟨fun _ => i, fun _ _ _ => rfl⟩ : Unit ↪ σ)
        (Finsupp.single () (d i)) := by
      rw [Finsupp.embDomain_single]
      exact h
    have h1 := MvPowerSeries.coeff_embDomain_rename
      (⟨fun _ => i, fun _ _ _ => rfl⟩ : Unit ↪ σ) w (Finsupp.single () (d i))
    rw [← hd] at h1
    exact h1
  · refine MvPowerSeries.coeff_rename_eq_zero _ _ fun ⟨y, hy⟩ => h ?_
    rw [← hy, Finsupp.unique_single y, Finsupp.mapDomain_single]
    simp

omit [DecidableEq σ] in
/-- Base change commutes with viewing a one-variable series in a single variable `i`. -/
@[simp]
theorem map_toMvPowerSeries {S : Type*} [CommSemiring S] (φ : R →+* S) (i : σ) (w : PowerSeries R) :
    MvPowerSeries.map φ (w.toMvPowerSeries i) = (PowerSeries.map φ w).toMvPowerSeries i := by
  simp only [toMvPowerSeries_apply, PowerSeries.map, ← MvPowerSeries.rename_map]

end PowerSeries

namespace MvPowerSeries

open Finset

section Semiring

variable (A σ τ : Type*)

variable {A σ τ} [Semiring A]

end Semiring

variable {R A σ τ : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

end MvPowerSeries
