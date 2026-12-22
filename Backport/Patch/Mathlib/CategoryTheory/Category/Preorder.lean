/-
Copyright (c) 2017 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stephen Morgan, Kim Morrison, Johannes Hölzl, Reid Barton

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.Order.Hom.Basic
import Mathlib.Data.ULift
public import Backport.Patch.Mathlib.Basic.Unique
public import Backport.Patch.Mathlib.Data.Subtype
public import Backport.Patch.Mathlib.Logic.Equiv.Prod
public import Backport.Patch.Mathlib.Order.Hom.Basic
public import Backport.Patch.Mathlib.Order.RelIso.Basic

/- Declarations of `Mathlib.CategoryTheory.Category.Preorder` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


/-!
# Preorders as categories

We install a category instance on any preorder. This is not to be confused with the category _of_
preorders, defined in `Order.Category.Preorder`.

We show that monotone functions between preorders correspond to functors of the associated
categories.

## Main definitions

* `homOfLE` and `leOfHom` provide translations between inequalities in the preorder, and
  morphisms in the associated category.
* `Monotone.functor` is the functor associated to a monotone function.
-/

@[expose] public section

universe u v

namespace Preorder

open CategoryTheory

-- see Note [lower instance priority]

end Preorder

namespace CategoryTheory

open Opposite

variable {X : Type u} [Preorder X]

end CategoryTheory

section

open CategoryTheory

variable {X : Type u} {Y : Type v} [Preorder X] [Preorder Y]

@[simp]
lemma Monotone.functor_map_homOfLE {f : X → Y} (hf : Monotone f) {a b : X} (h : a ≤ b) :
    hf.functor.map (homOfLE h) = homOfLE (hf h) :=
  rfl

-- Faithfulness is automatic because preorder categories are thin

end

section Preorder

variable {X : Type u} {Y : Type v} [Preorder X] [Preorder Y]

namespace CategoryTheory.Functor

end CategoryTheory.Functor

namespace OrderHom

open CategoryTheory

end OrderHom

end Preorder

section PartialOrder

namespace CategoryTheory

variable {X : Type u} {Y : Type v} [PartialOrder X] [PartialOrder Y]

-- `@[simps]` on `Equivalence.toOrderIso` produces lemmas that fail the `simpNF` linter,
-- so we provide them by hand:

end CategoryTheory

end PartialOrder

open CategoryTheory
