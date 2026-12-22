/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Localization.Basic
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.RingTheory.Ideal.Colon
public import Backport.Patch.Mathlib.Algebra.Polynomial.Degree.Operations
public import Backport.Patch.Mathlib.Algebra.Squarefree.Basic
public import Backport.Patch.Mathlib.Algebra.Star.Module
public import Backport.Patch.Mathlib.Algebra.Star.StarAlgHom
public import Backport.Patch.Mathlib.Data.Matrix.Basic
public import Backport.Patch.Mathlib.Data.Sym.Sym2
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.GroupTheory.Subgroup.Simple
public import Backport.Patch.Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.TensorProduct.Tower
public import Backport.Patch.Mathlib.RingTheory.Ideal.Quotient.Operations
public import Backport.Patch.Mathlib.RingTheory.Localization.FractionRing


/-!
This file proves the following facts about submodules and localized modules:

* `IsLocalizedModule.mk'_mem_iff`: a fraction `f x / s` lies in a submodule over the localization
  exactly when `f x` does.
* `Submodule.localized'_one`: the localization of the image of `A` in an algebra `B` is the image
  of the localized base ring `A'` in the localized algebra `B'`.
* `Submodule.isTorsion'_quotient_iff_localized'_eq_top`: a submodule spans after localization
  exactly when its quotient is torsion for the denominators.
* `Submodule.isTorsion'_quotient_sup_iff`: the corresponding criterion for the sum of two
  submodules, as used for the integral old/new index in level change.
* `LinearMap.localizedMap_injective_iff_subsingleton_localized_ker`: a localized linear map is
  injective exactly when the localization of its kernel vanishes, the companion of Mathlib's
  `LinearMap.localizedMap_surjective_iff_subsingleton_localized_coker`.
* `Submodule.FG.exists_smul_mem_of_le_span`: clearing denominators uniformly. When `F` is the
  localization of `R` at `S`, every finitely generated `R`-submodule of the `F`-span of an
  `R`-submodule `M` is carried into `M` by a single element of `S`. This is the uniform version of
  Mathlib's `multiple_mem_span_of_mem_localization_span`.
* `Submodule.isLocalizedModule_subtype_of_span_eq_top`: when `F` is the localization of `R` at
  `S`, the inclusion of an `R`-submodule spanning an `F`-module is a localization at `S`.
* `Submodule.isBaseChange_subtype_of_span_eq_top`: the same inclusion exhibits the ambient
  module as the scalar extension of the submodule to `F`.
-/

public section

namespace Submodule

variable {A B : Type*} [CommSemiring A] [CommSemiring B] [Algebra A B] (S : Submonoid A)
  (A' B' : Type*) [CommSemiring A'] [CommSemiring B'] [Algebra A A'] [IsLocalization S A']
  [Algebra B B'] [IsLocalization (Algebra.algebraMapSubmonoid B S) B'] [Algebra A' B']
  [Algebra A B'] [IsScalarTower A A' B'] [IsScalarTower A B B']

section ClearDenominators

variable {R F E : Type*} [CommSemiring R] [CommSemiring F] [AddCommMonoid E] [Algebra R F]
  (S : Submonoid R) [IsLocalization S F] [Module F E] [Module R E] [IsScalarTower R F E]
  {M : Submodule R E}

variable (M) in
/-- If `F` is the localization of `R` at `S`, the inclusion of an `R`-submodule spanning the
ambient `F`-module, such as a full lattice, is a localization of `R`-modules at `S`. -/
theorem isLocalizedModule_subtype_of_span_eq_top (hM : span F (M : Set E) = ⊤) :
    IsLocalizedModule S M.subtype := by
  have := isLocalizedModule_id S E F
  let e := (LinearEquiv.ofTop (M.localized' F S LinearMap.id)
    (by simpa [localized'_eq_span] using hM)).restrictScalars R
  have h : e.toLinearMap ∘ₗ M.toLocalized' F S LinearMap.id = M.subtype := by ext; simp [e]
  exact h ▸ IsLocalizedModule.of_linearEquiv S _ e

end ClearDenominators

end Submodule

section QuotientTorsion

variable {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module A N]
  [IsScalarTower R A N]

end QuotientTorsion

namespace Submodule

variable {R M M' : Type*} [CommSemiring R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M']

variable (S : Type*) [CommSemiring S] [Algebra R S] [Module S M']
  [IsScalarTower R S M']

end Submodule
