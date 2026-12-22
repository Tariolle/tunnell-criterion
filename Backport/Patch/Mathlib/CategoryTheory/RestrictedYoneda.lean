/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.CategoryTheory.ShrinkYoneda
public import Backport.Patch.Mathlib.Basic.Unique
public import Backport.Patch.Mathlib.CategoryTheory.Category.Preorder
public import Backport.Patch.Mathlib.Data.Subtype
public import Backport.Patch.Mathlib.Logic.Equiv.Prod
public import Backport.Patch.Mathlib.Logic.Equiv.Set
public import Backport.Patch.Mathlib.Order.Hom.Basic
public import Backport.Patch.Mathlib.Order.RelIso.Basic

/- Declarations of `Mathlib.CategoryTheory.RestrictedYoneda` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


/-!
# The restricted Yoneda functor

If `F : C ⥤ D` is a functor and `D` is a locally `w`-small category,
we define a functor `Presheaf.restrictedShrinkYoneda : D ⥤ Cᵒᵖ ⥤ Type w`
which sends `Y : D` and `X : Cᵒᵖ` to a type that is equivalent to
`F.obj X.unop ⟶ Y`. (We also provide `restrictedYoneda` and
`restrictedULiftYoneda` variants.)

## References
* [S. MacLane, I. Moerdijk, *Sheaves in Geometry and Logic*][MM92]
-/

@[expose] public section

universe w v v' u u'

namespace CategoryTheory.Presheaf

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]

end CategoryTheory.Presheaf
