/-
Copyright (c) 2019 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov, Kim Morrison, Simon Hudon

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Opposite
public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.CategoryTheory.Groupoid
public import Backport.Patch.Mathlib.Basic.Unique
public import Backport.Patch.Mathlib.Data.Subtype
public import Backport.Patch.Mathlib.Logic.Equiv.Prod
public import Backport.Patch.Mathlib.Logic.Equiv.Set
public import Backport.Patch.Mathlib.Order.Hom.Basic
public import Backport.Patch.Mathlib.Order.RelIso.Basic

/- Declarations of `Mathlib.CategoryTheory.Endomorphism` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


/-!
# Endomorphisms

Definition and basic properties of endomorphisms and automorphisms of an object in a category.

For each `X : C`, we define a monoid `CategoryTheory.End X` which is a `1`-field structure
that is equipped with a bijection with `X ⟶ X`. Similarly, we define the
group `CategoryTheory.Aut X`, which is equipped with a bijection with `X ≅ X`.
-/

@[expose] public section

universe v v' u u'

namespace CategoryTheory

namespace End

section Struct

variable {C : Type u} [CategoryStruct.{v} C] (X : C)

variable {X}

end Struct

section MulAction

variable {C : Type u} [Category.{v} C]

end MulAction

end End

variable {C : Type u} [Category.{v} C] (X : C)

namespace Aut

end Aut

namespace Functor

variable {D : Type u'} [Category.{v'} D] (f : C ⥤ D)

namespace FullyFaithful

variable {f}
variable (hf : FullyFaithful f)

end FullyFaithful

end Functor

end CategoryTheory
