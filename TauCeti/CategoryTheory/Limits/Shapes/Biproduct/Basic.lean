/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Algebra.Homology.CommSq
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
public import Mathlib.CategoryTheory.Limits.Shapes.CombinedProducts
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Backport.Patch.Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Backport.Patch.Mathlib.Algebra.Ring.Parity
public import Backport.Patch.Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Endomorphism
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Backport.Patch.Mathlib.Order.Fin.Basic


/-!
This file records generic categorical properties of binary biproducts. A biproduct map factors
through the maps obtained by changing one summand at a time, and the squares obtained by adjoining
an identity summand are pushouts or pullbacks. The biproduct of two cokernels is the cokernel of
the biproduct of the two morphisms (`CategoryTheory.Limits.CokernelCofork.isColimitBiprod`); this
is the biproduct analogue of Mathlib's `CategoryTheory.Limits.CokernelCofork.isColimitTensor`.
For functors preserving zero morphisms, biproduct preservation is stable under composition
and follows from preservation of products and coproducts of the same shape. The short complex
of a mapped commutative square agrees with the mapped short complex through the canonical
biproduct comparison.

In a category with zero morphisms, a zero object and binary biproducts give all finite biproducts
(`TauCeti.hasFiniteBiproducts_of_hasBinaryBiproducts`), and a biproduct indexed by
`Option J` splits off its `none` summand (`TauCeti.biproductOptionIso`); the latter is the
inductive step for computing additive invariants of finite biproducts, with explicit factorizations
of `biproduct.desc` and `biproduct.lift` through an isomorphism on the `some` summands
(`TauCeti.biproductOptionIso_hom_comp_biprod_desc`,
`TauCeti.biprod_lift_comp_biproductOptionIso_inv`). Similarly, `TauCeti.biproductSumIso` splits a
sum-indexed biproduct into its two indexed parts. A biproduct `⨁ f` is the binary biproduct of
one summand `f j` and the biproduct of the remaining summands (`TauCeti.biproductSubtypeNeIso`),
which is the inductive step of arguments that peel off one summand at a time; in a preadditive
category the underlying decomposition of the identity is
`TauCeti.biproduct_π_ι_add_toSubtype_fromSubtype`. Restricting a biproduct to the summands
satisfying a predicate `p` is an isomorphism whenever all excluded summands are zero objects
(`TauCeti.biproductSubtypeIsoOfIsZero`). Reindexing the family of a biproduct descent or lift along
an equivalence preserves and reflects being an isomorphism
(`TauCeti.isIso_biproductDesc_iff_of_equiv`, `TauCeti.isIso_biproductLift_iff_of_equiv`). A
biproduct over an empty index type is zero (`TauCeti.isZero_biproduct_of_isEmpty`). The comparison
isomorphism between the points of two limit bicones of one family carries inclusions to inclusions
(`CategoryTheory.Limits.Bicone.ι_comp_conePointUniqueUpToIso_hom`). The point of a bilimit
bicone is zero exactly when every summand is
(`CategoryTheory.Limits.Bicone.IsBilimit.isZero_pt_iff`).
An additive functor which
kills one summand of a binary biproduct inverts the projection onto the other
(`CategoryTheory.Functor.isIso_map_biprod_fst_of_isZero`), and its comparison
`F.obj (X ⊞ Y) ≅ F.obj X ⊞ F.obj Y` with the sign `-1` on the second component turns the image of a
Mayer–Vietoris sequence into a Mayer–Vietoris sequence (`CategoryTheory.Functor.mapBiprodNegIso`).
The biproduct comparison
`F.obj (X ⊞ Y) ⟶ F.obj X ⊞ F.obj Y` is natural (`CategoryTheory.Functor.biprodComparison_natural`)
and compatible with lifts. Unlike the `Functor.mapBiprod` lemmas, these statements need no
preservation hypothesis. For a functor preserving a binary biproduct, the inverse of
`Functor.mapBiprod` followed by the images of the projections is the pair of projections
(`CategoryTheory.Functor.mapBiprod_inv_map_fst`, `CategoryTheory.Functor.mapBiprod_inv_map_snd`),
and morphisms into `F.obj (X ⊞ Y)` are determined by their composites with the images of the
projections (`CategoryTheory.Functor.map_biprod_hom_ext`). Commutative squares into the images
under a functor combine into squares through lifts into and descents out of binary biproducts
(`CategoryTheory.Functor.comp_map_biprod_lift` and `CategoryTheory.Functor.biprod_desc_comp_map`).
For a functor preserving zero morphisms, the comparison maps
`biprod.lift (F.map biprod.fst) (F.map biprod.snd)` and
`biprod.desc (F.map biprod.inl) (F.map biprod.inr)`, the simp normal forms of the two components
of `Functor.mapBiprod`, carry `F` of the inclusions to the inclusions and the projections to `F` of
the projections (`CategoryTheory.Functor.map_biprod_inl_comp_biprod_lift_map`,
`CategoryTheory.Functor.biprod_desc_map_comp_map_biprod_fst` and their siblings); again no
preservation hypothesis is needed. When `F` preserves the biproduct and its target is
preadditive, an automorphism of `F(X ⊞ Y)` which fixes `F` of the first inclusion and induces the
identity along `F` of the second projection becomes, under `F.mapBiprod X Y`, the unipotent
automorphism given by its off-diagonal block
(`CategoryTheory.Functor.mapBiprod_symm_trans_trans_eq_unipotentLower`).
For a functor out of `Cᵒᵖ`, the comparison `F.obj (op (X ⊞ Y)) ≅ F.obj (op X) ⊞ F.obj (op Y)`
through `biprod.opIso` has inverse given by the images of the projections
(`CategoryTheory.Functor.mapIso_biprod_opIso_trans_mapBiprod_inv`), and it identifies the lift of
the images of two maps `f`, `g` with the image of `biprod.desc f g`
(`CategoryTheory.Functor.biprod_lift_map_op_comp_mapIso_biprod_opIso_trans_mapBiprod_inv`).
-/

public section

namespace CategoryTheory.CommSq

open Limits

universe v w u u'

end CategoryTheory.CommSq

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe v w w' u u'

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

variable {J : Type w} (f : Option J → C) [HasBiproduct f]
  [HasBiproduct fun j => f (some j)] [HasBinaryBiproduct (f none) (⨁ fun j => f (some j))]

end TauCeti

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe v w u

section IsEmpty

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

end IsEmpty

section SubtypeNe

variable {C : Type u} [Category.{v} C] {J : Type w} (f : J → C) (j : J)

section Additive

variable [Preadditive C] [HasBiproduct f] [HasBiproduct (Subtype.restrict (· ≠ j) f)]

end Additive

variable [HasZeroMorphisms C] [HasBiproduct f] [HasBiproduct (Subtype.restrict (· ≠ j) f)]
  [HasBinaryBiproduct (f j) (⨁ Subtype.restrict (· ≠ j) f)]

end SubtypeNe

section SubtypeZero

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {J : Type w} (f : J → C) (p : J → Prop)
  [HasBiproduct f] [HasBiproduct (Subtype.restrict p f)]

end SubtypeZero

section Reindex

universe w'

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {J : Type w} {K : Type w'}
  (e : J ≃ K) {M : K → C} [HasBiproduct M] [HasBiproduct fun a ↦ M (e a)]

end Reindex

end TauCeti

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {D : Type u'} [Category.{w'} D] [HasZeroMorphisms D]
  {E : Type*} [Category* E] [HasZeroMorphisms E]

end CategoryTheory.Limits

namespace CategoryTheory.Functor

open Limits

variable {C : Type u} {D : Type v} [Category.{w} C] [Category.{w'} D] [Preadditive C]
  [Preadditive D] (F : C ⥤ D) [F.Additive]

/-- An additive functor which sends the second summand of a binary biproduct to a zero object
sends the first projection to an isomorphism, with inverse the image of the first inclusion. -/
theorem isIso_map_biprod_fst_of_isZero (X Y : C) [HasBinaryBiproduct X Y]
    (hY : IsZero (F.obj Y)) : IsIso (F.map (biprod.fst : X ⊞ Y ⟶ X)) := by
  refine ⟨F.map biprod.inl, ?_, ?_⟩
  · rw [← F.map_comp, eq_sub_of_add_eq biprod.total]
    simp [hY.eq_zero_of_tgt (F.map biprod.snd)]
  · rw [← F.map_comp, biprod.inl_fst, F.map_id]

section Comparison

variable {C : Type u} {D : Type v} [Category.{w} C] [Category.{w'} D] [HasZeroMorphisms C]
  [HasZeroMorphisms D] (F : C ⥤ D)

section PreservesZeroMorphisms

variable [F.PreservesZeroMorphisms] (X Y : C) [HasBinaryBiproduct X Y]
  [HasBinaryBiproduct (F.obj X) (F.obj Y)]

end PreservesZeroMorphisms

end Comparison

section MapBiprod

variable {C : Type u} {D : Type v} [Category.{w} C] [Category.{w'} D] [HasZeroMorphisms C]
  [HasZeroMorphisms D] (F : C ⥤ D) [F.PreservesZeroMorphisms] (X Y : C) [HasBinaryBiproduct X Y]
  [PreservesBinaryBiproduct X Y F]

end MapBiprod

section Unipotent

variable {C : Type u} {D : Type v} [Category.{w} C] [Category.{w'} D] [HasZeroMorphisms C]
  [Preadditive D] [HasBinaryBiproducts D] (F : C ⥤ D) [F.PreservesZeroMorphisms] {X Y : C}
  [HasBinaryBiproduct X Y] [PreservesBinaryBiproduct X Y F]

end Unipotent

section Op

open Opposite

variable {C : Type u} {D : Type v} [Category.{w} C] [Category.{w'} D] [HasZeroMorphisms C]
  [HasZeroMorphisms D] (F : Cᵒᵖ ⥤ D) (X Y : C) [HasBinaryBiproduct X Y]
  [F.PreservesZeroMorphisms] [PreservesBinaryBiproduct (op X) (op Y) F]

end Op

end CategoryTheory.Functor

namespace CategoryTheory.Limits.CokernelCofork

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {X₁ Y₁ : C} {f₁ : X₁ ⟶ Y₁} {c₁ : CokernelCofork f₁}
  {X₂ Y₂ : C} {f₂ : X₂ ⟶ Y₂} {c₂ : CokernelCofork f₂}
  [HasBinaryBiproduct X₁ X₂] [HasBinaryBiproduct Y₁ Y₂] [HasBinaryBiproduct c₁.pt c₂.pt]

end CategoryTheory.Limits.CokernelCofork

namespace CategoryTheory.Limits.Bicone

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {J : Type w} {F : J → C}

end CategoryTheory.Limits.Bicone
