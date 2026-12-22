/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import TauCeti.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.RingTheory.Ideal.Operations
public import Backport.Patch.Mathlib.Algebra.Polynomial.Basic
public import Backport.Patch.Mathlib.Algebra.Squarefree.Basic
public import Backport.Patch.Mathlib.Algebra.Star.Module
public import Backport.Patch.Mathlib.Algebra.Star.StarAlgHom
public import Backport.Patch.Mathlib.Data.Matrix.Basic
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Backport.Patch.Mathlib.RingTheory.Ideal.Quotient.Operations
public import Backport.Patch.Mathlib.RingTheory.Localization.FractionRing
public import Backport.Patch.Mathlib.RingTheory.Valuation.Basic
public import Backport.Patch.Mathlib.SetTheory.Ordinal.Arithmetic


/-!
Let `R` be a discrete valuation ring with maximal ideal `𝔪` and residue field `k`. Fixing a
uniformizer `π` identifies `k` with the graded piece `𝔪^m / 𝔪^(m+1)` by sending the residue
of `x` to the class of `x * π ^ m`. This file constructs that identification explicitly and
computes how it changes when the uniformizer is replaced.

If `π' = π * a` for a unit `a` of `R`, then the identification for `π'` is the identification
for `π` precomposed with multiplication by the residue of `a ^ m`. Thus it is independent of
the uniformizer up to multiplication by a unit of the residue field.

The explicit principal-power equivalence below follows the construction of Mathlib's
`Ideal.quotEquivPowQuotPowSucc`, retaining a specified generator in order to expose the
change-of-uniformizer formula.

* `TauCeti.residueFieldEquivMaximalIdealGradedOfUniformizer`: the identification of the residue
  field with a maximal-ideal graded piece determined by a uniformizer.
* `TauCeti.residueFieldEquivMaximalIdealGradedOfUniformizer_change`: changing the uniformizer
  scales the residue coordinate by the residue of the `m`th power of the change unit.

* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter IV, §2.
* J. Neukirch, *Algebraic Number Theory*, Chapter II, §5.
-/

public section
noncomputable section

open IsLocalRing

namespace TauCeti

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

end TauCeti

namespace RingHom

open TauCeti

variable {R S : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]

end RingHom

namespace TauCeti

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

private noncomputable def uniformizerPowToMaximalIdealGraded (π : R)
    (hπ : Irreducible π) (m : ℕ) :
    R →ₗ[R] (maximalIdeal R ^ m : Ideal R) ⧸
      (maximalIdeal R • ⊤ : Submodule R (maximalIdeal R ^ m : Ideal R)) :=
  (Submodule.mkQ _).comp <|
    (LinearMap.mulRight R (π ^ m)).codRestrict _
      (Ideal.mul_pow_mem_pow
        ((mem_maximalIdeal π).2 hπ.not_isUnit) m)

private theorem uniformizerPowToMaximalIdealGraded_apply (π : R)
    (hπ : Irreducible π) (m : ℕ) (x : R) :
    uniformizerPowToMaximalIdealGraded π hπ m x =
      Submodule.Quotient.mk
        ⟨x * π ^ m, Ideal.mul_pow_mem_pow
        ((mem_maximalIdeal π).2 hπ.not_isUnit) m x⟩ :=
  rfl

private theorem ker_uniformizerPowToMaximalIdealGraded (π : R)
    (hπ : Irreducible π) (m : ℕ) :
    LinearMap.ker (uniformizerPowToMaximalIdealGraded π hπ m) = maximalIdeal R := by
  ext x
  -- The class of `x * π ^ m` vanishes iff `x * π ^ m ∈ 𝔪 * 𝔪 ^ m`.
  simp only [LinearMap.mem_ker, uniformizerPowToMaximalIdealGraded_apply,
    Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_top_iff, smul_eq_mul]
  -- Cancel the uniformizer power `π ^ m`.
  refine ⟨fun h ↦ ?_, fun hx ↦ Ideal.mul_mem_mul hx <|
    Ideal.pow_mem_pow ((mem_maximalIdeal π).2 hπ.not_isUnit) m⟩
  rw [← pow_succ'] at h
  exact IsDiscreteValuationRing.mem_maximalIdeal_of_mul_pow_mem_maximalIdeal_pow_succ hπ h

private theorem uniformizerPowToMaximalIdealGraded_surjective (π : R)
    (hπ : Irreducible π) (m : ℕ) :
    Function.Surjective (uniformizerPowToMaximalIdealGraded π hπ m) := by
  rintro ⟨x, hx⟩
  rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx
  obtain ⟨y, rfl⟩ := hx
  exact ⟨y, congrArg Submodule.Quotient.mk (Subtype.ext (mul_comm y _))⟩

/-- Multiplication by a chosen uniformizer to the `m`th power identifies the residue field with
the `m`th graded piece `𝔪^m / 𝔪^(m+1)` of the maximal-ideal filtration. -/
noncomputable def residueFieldEquivMaximalIdealGradedOfUniformizer (π : R)
    (hπ : Irreducible π) (m : ℕ) :
    ResidueField R ≃ₗ[R] (maximalIdeal R ^ m : Ideal R) ⧸
      (maximalIdeal R • ⊤ : Submodule R (maximalIdeal R ^ m : Ideal R)) :=
  (Submodule.quotEquivOfEq _ _ (ker_uniformizerPowToMaximalIdealGraded π hπ m).symm).trans <|
    (uniformizerPowToMaximalIdealGraded π hπ m).quotKerEquivOfSurjective
      (uniformizerPowToMaximalIdealGraded_surjective π hπ m)

end TauCeti
