/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.RingTheory.Ideal.Maps
public import Backport.Patch.Mathlib.Algebra.Star.Module
public import Backport.Patch.Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Pi
public import Backport.Patch.Mathlib.LinearAlgebra.TensorProduct.Tower
public import Backport.Patch.Mathlib.RingTheory.Ideal.Maps
public import Backport.Patch.Mathlib.RingTheory.Localization.FractionRing


/-!
If `f : M →ₗ[R] N` and `g : M' →ₗ[R] N'` exhibit the `S`-modules `N` and `N'` as base changes of
`M` and `M'` along `R → S`, then `m ⊗ m' ↦ f m ⊗ g m'` exhibits `N ⊗[S] N'` as the base change of
`M ⊗[R] M'`. On the concrete models this is Mathlib's
`TensorProduct.AlgebraTensorModule.distribBaseChange`,
`S ⊗[R] (M ⊗[R] M') ≃ (S ⊗[R] M) ⊗[S] (S ⊗[R] M')`; the statement here is its form for the
abstract `IsBaseChange` interface, alongside Mathlib's `IsBaseChange.prodMap` for products.
Mathlib's `isBaseChange_tensorProduct_map` is the analogous statement when only one factor is
base changed and the tensor product stays over the base ring.

If `f : M →ₗ[R] N` exhibits `N` as the base change of `M` along `R → S`, then the `S`-linear map
`S ⊗[R] M →ₗ[S] N` it induces, Mathlib's `LinearMap.liftBaseChange`, is bijective: it is the
equivalence `IsBaseChange.equiv`. Conversely, this bijectivity characterizes base changes. A
linear map between two base changes of `M` that is compatible with the base-change maps is
bijective.
The original map `f` is also injective whenever the scalar-unit map `m ↦ 1 ⊗ m` is injective.

Base change of linear maps is compatible with the induced maps `S ⊗[R] M →ₗ[S] N`: a commutative
square of `R`-linear maps gives a commutative square of the induced `S`-linear maps. The map
induced on a finite product is injective as soon as each factor induces an injective map.

For any localization, extension also preserves injectivity of a linear map into a module over
the localized semiring, without requiring its image to span the target.

The image of a base change map spans its target over the extended scalars, and for an
`R'`-algebra `A` the tensors `a ⊗ f m` generate `A ⊗[R'] M'` additively.

* `Module.Basis.isBaseChange_of_map_basis`: a map carrying a basis to a basis over extended
  scalars is a base-change map.
* `Module.Basis.isPushout_of_algebraMap_eq`: compatible bases identify an algebra as the scalar
  extension of an under-semiring model.
* `IsBaseChange.tensorProduct`: a tensor product of base changes is a base change of the tensor
  product.
* `IsBaseChange.liftBaseChange_bijective`, `IsBaseChange.liftBaseChange_injective`: the map
  `S ⊗[R] M →ₗ[S] N` induced by a base change is bijective, in particular injective.
* `IsBaseChange.iff_liftBaseChange_bijective`: conversely, bijectivity of the induced map
  characterizes base changes.
* `IsBaseChange.bijective_of_comp_eq`: a linear map between two base changes of the same module
  that is compatible with the base-change maps is bijective.
* `IsBaseChange.injective_of_tensorProduct_mk_injective`: a base-change map is injective when
  the scalar-unit map `M → S ⊗[R] M` is injective.
* `IsBaseChange.of_surjective_algebraMap`: along a surjective `algebraMap R S`, every bijective
  `R`-linear map to an `S`-module is a base-change map.
* `LinearMap.liftBaseChange_comp_baseChange`: naturality of the induced map `S ⊗[R] M → N`.
* `LinearMap.liftBaseChange_pi_injective`: injectivity of the induced map on finite products.
* `LinearMap.liftBaseChange_injective`: extension to a localization preserves injectivity of a
  map into a module over the localized semiring, without a full-span hypothesis.
* `IsBaseChange.span_range_eq_top`: the image of a base change map spans its target over `R'`.
* `IsBaseChange.span_image_eq_map_baseChange`: the span of the image of a submodule under a base
  change map is its extension of scalars.
* `IsBaseChange.cancelBaseChange`: for a base change `f : M → M'` along `R → R'` and an
  `R'`-algebra `A`, the isomorphism `A ⊗[R'] M' ≃ A ⊗[R] M` sending `a ⊗ f m` to `a ⊗ m`.
* `IsBaseChange.cancelBaseChange_trans_cancelBaseChange`: cancelling two successive base changes
  is cancelling the composite base change.
* `IsBaseChange.tensorProduct_induction`: induction on `A ⊗[R'] M'` over the tensors `a ⊗ f m`.
* `IsBaseChange.restrictScalars_cancelBaseChange`: for a ring `A`, `cancelBaseChange` is Mathlib's
  `R'`-linear `IsBaseChange.tensorEquiv`.
* `IsBaseChange.liftₛₗ`, `IsBaseChange.liftₛₗ_apply`, `IsBaseChange.eq_liftₛₗ_iff`: extending a
  `γ`-semilinear map along a base change `IsBaseChange R' h` to a `γ'`-semilinear map characterized
  by its values on the image of `h`.
-/

public section

open scoped TensorProduct

/-- A linear map carrying a basis to a basis over the extended scalars is a base-change map. -/
theorem Module.Basis.isBaseChange_of_map_basis
    {A S M N ι : Type*} [CommSemiring A] [CommSemiring S] [Algebra A S]
    [AddCommMonoid M] [Module A M] [AddCommMonoid N] [Module A N] [Module S N]
    [IsScalarTower A S N] (c : Basis ι A M) (b : Basis ι S N) (f : M →ₗ[A] N)
    (h : ∀ i, f (c i) = b i) : IsBaseChange S f := by
  have he : (Finsupp.linearCombination A b).comp c.repr.toLinearMap = f := by
    apply c.ext
    intro i
    simp [h]
  have hbase := (IsBaseChange.of_basis A b).comp_equiv c.repr (Finsupp.linearCombination A b)
  rwa [he] at hbase

variable {R S M M' N N' : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]
  [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M']
  [AddCommMonoid N] [Module R N] [Module S N] [IsScalarTower R S N]
  [AddCommMonoid N'] [Module R N'] [Module S N'] [IsScalarTower R S N']

section

variable (S) {M₁ M₂ N₁ N₂ : Type*} [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommMonoid N₁]
  [AddCommMonoid N₂] [Module R M₁] [Module R M₂] [Module R N₁] [Module R N₂] [Module S N₁]
  [Module S N₂] [IsScalarTower R S N₁] [IsScalarTower R S N₂]

end

section

variable {R K M V : Type*} [CommSemiring R] [CommSemiring K] [Algebra R K]
variable [AddCommMonoid M] [Module R M]
variable [AddCommMonoid V] [Module R V] [Module K V] [IsScalarTower R K V]

/-- For a localization `K = S⁻¹R`, extension of an injective `R`-linear map into a `K`-module
remains injective. Neither freeness, finite generation nor a full-span hypothesis is needed. -/
theorem LinearMap.liftBaseChange_injective (f : M →ₗ[R] V) (S : Submonoid R)
    [IsLocalization S K] (hf : Function.Injective f) : Function.Injective (f.liftBaseChange K) := by
  refine IsLocalizedModule.injective_of_map_eq S (TensorProduct.mk R K M 1)
    (g := (f.liftBaseChange K).restrictScalars R) ?_
  intro x y h
  exact congrArg (fun m ↦ 1 ⊗ₜ[R] m) (hf (by simpa using h))

end

namespace IsBaseChange

section CancelBaseChange

variable {R R' M M' : Type*} [CommSemiring R] [CommSemiring R'] [Algebra R R'] [AddCommMonoid M]
  [Module R M] [AddCommMonoid M'] [Module R' M'] [Module R M'] [IsScalarTower R R' M']
  {f : M →ₗ[R] M'} (hf : IsBaseChange R' f)
  (A : Type*) [CommSemiring A] [Algebra R A] [Algebra R' A] [IsScalarTower R R' A]

end CancelBaseChange

section CancelBaseChangeTrans

variable {R R' R'' M M' M'' : Type*} [CommSemiring R] [CommSemiring R'] [CommSemiring R'']
  [Algebra R R'] [Algebra R' R''] [Algebra R R''] [AddCommMonoid M]
  [Module R M] [AddCommMonoid M'] [Module R' M'] [Module R M'] [IsScalarTower R R' M']
  [AddCommMonoid M''] [Module R'' M''] [Module R' M''] [Module R M''] [IsScalarTower R' R'' M'']
  [IsScalarTower R R'' M''] [IsScalarTower R R' M''] {f : M →ₗ[R] M'} {g : M' →ₗ[R'] M''}
  (hf : IsBaseChange R' f) (hg : IsBaseChange R'' g)
  (hgf : IsBaseChange R'' (g.restrictScalars R ∘ₗ f))
  (A : Type*) [CommSemiring A] [Algebra R A] [Algebra R' A] [Algebra R'' A]
  [IsScalarTower R R' A] [IsScalarTower R' R'' A] [IsScalarTower R R'' A]

end CancelBaseChangeTrans

section Induction

variable {R R' M M' : Type*} [CommSemiring R] [CommSemiring R'] [Algebra R R'] [AddCommMonoid M]
  [Module R M] [AddCommMonoid M'] [Module R' M'] [Module R M'] [IsScalarTower R R' M']
  {f : M →ₗ[R] M'} (hf : IsBaseChange R' f)
  (A : Type*) [CommSemiring A] [Algebra R' A]

end Induction

section TensorEquiv

variable {R R' M M' : Type*} [CommSemiring R] [CommSemiring R'] [Algebra R R'] [AddCommMonoid M]
  [Module R M] [AddCommMonoid M'] [Module R' M'] [Module R M'] [IsScalarTower R R' M']
  {f : M →ₗ[R] M'} (hf : IsBaseChange R' f)
  (A : Type*) [CommRing A] [Algebra R A] [Algebra R' A] [IsScalarTower R R' A]

end TensorEquiv

section LiftSemilinear

variable {R R' S M M' N : Type*} [CommSemiring R] [CommSemiring R'] [Algebra R R']
  [Semiring S] [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M'] [Module R' M']
  [IsScalarTower R R' M'] [AddCommMonoid N] [Module S N]
  {h : M →ₗ[R] M'} (hbc : IsBaseChange R' h) {γ : R →+* S} (γ' : R' →+* S)
  [RingHomCompTriple (algebraMap R R') γ' γ]

end LiftSemilinear

end IsBaseChange
