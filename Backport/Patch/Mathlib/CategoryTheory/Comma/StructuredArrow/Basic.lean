/-
Copyright (c) 2021 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Topaz, Kim Morrison

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.PUnit
public import Backport.Patch.Mathlib.Basic.Unique
public import Backport.Patch.Mathlib.CategoryTheory.Category.Preorder
public import Backport.Patch.Mathlib.Data.Subtype
public import Backport.Patch.Mathlib.Logic.Equiv.Prod
public import Backport.Patch.Mathlib.Logic.Equiv.Set
public import Backport.Patch.Mathlib.Order.Hom.Basic
public import Backport.Patch.Mathlib.Order.RelIso.Basic

/- Declarations of `Mathlib.CategoryTheory.Comma.StructuredArrow.Basic` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# The category of "structured arrows"

For `T : C ⥤ D`, a `T`-structured arrow with source `S : D`
is just a morphism `S ⟶ T.obj Y`, for some `Y : C`.

These form a category with morphisms `g : Y ⟶ Y'` making the obvious diagram commute.

We prove that `𝟙 (T.obj Y)` is the initial object in `T`-structured objects with source `T.obj Y`.
-/

@[expose] public section

namespace CategoryTheory

-- morphism levels before object levels. See note [category theory universes].
universe v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {A : Type u₃} [Category.{v₃} A] {B : Type u₄} [Category.{v₄} B]

namespace StructuredArrow

section

variable {S : D} {T : C ⥤ D}

variable {X Y : StructuredArrow S T} (f : X ⟶ Y)

end

variable {S S' S'' : D} {Y Y' Y'' : C} {T T' : C ⥤ D}

open CategoryTheory.Limits

section

variable {L : D} {R : C ⥤ D} {L' : B} {R' : A ⥤ B} {F : C ⥤ A} {G : D ⥤ B}
  (α : L' ⟶ G.obj L) (β : R ⋙ G ⟶ F ⋙ R')

end

namespace IsUniversal

variable {f g : StructuredArrow S T}

end IsUniversal

end StructuredArrow

namespace CostructuredArrow

section

variable {S : C ⥤ D} {T : D}

variable {X Y : CostructuredArrow S T} (f : X ⟶ Y)


end

variable {T T' T'' : D} {Y Y' Y'' : C} {S S' : C ⥤ D}

open CategoryTheory.Limits

section

variable {U : A ⥤ B} {V : B} {F : C ⥤ A} {G : D ⥤ B}
  (α : F ⋙ U ⟶ S ⋙ G) (β : G.obj T ⟶ V)

end

namespace IsUniversal

variable {f g : CostructuredArrow S T}

end IsUniversal

end CostructuredArrow

namespace Functor

variable {E : Type u₃} [Category.{v₃} E]

end Functor

open Opposite

namespace StructuredArrow

end StructuredArrow

namespace CostructuredArrow

end CostructuredArrow

section Pre

variable {E : Type u₃} [Category.{v₃} E] (F : C ⥤ D) {G : D ⥤ E} {e : E}

end Pre

section Prod

section

variable {C' : Type u₃} [Category.{v₃} C'] {D' : Type u₄} [Category.{v₄} D']
  (S : D) (S' : D') (T : C ⥤ D) (T' : C' ⥤ D')

end

section

variable {C' : Type u₃} [Category.{v₃} C'] {D' : Type u₄} [Category.{v₄} D']
  (S : C ⥤ D) (S' : C' ⥤ D') (T : D) (T' : D')

end

end Prod

namespace Comma

variable {T : Type u₅} [Category.{v₅} T] (L : A ⥤ T) (R : B ⥤ T)

end Comma

end CategoryTheory
