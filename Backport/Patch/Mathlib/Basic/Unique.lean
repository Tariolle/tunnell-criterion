/-
Copyright (c) 2019 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.Basic.Unique
public import Mathlib.Basic.IsEmpty.Defs
public import Mathlib.Logic.Function.Basic
public import Mathlib.Tactic.Inhabit

/- Declarations of `Mathlib.Basic.Unique` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


/-!
# Types with a unique term

In this file we define a typeclass `Unique`,
which expresses that a type has a unique term.
In other words, a type that is `Inhabited` and a `Subsingleton`.

## Main declaration

* `Unique`: a typeclass that expresses that a type has a unique term.

## Main statements

* `Unique.mk'`: an inhabited subsingleton type is `Unique`. This cannot be an instance because it
  would lead to loops in typeclass inference.

* `Function.Surjective.unique`: if the domain of a surjective function is `Unique`, then its
  codomain is `Unique` as well.

* `Function.Injective.subsingleton`: if the codomain of an injective function is `Subsingleton`,
  then its domain is `Subsingleton` as well.

* `Function.Injective.unique`: if the codomain of an injective function is `Subsingleton` and its
  domain is `Inhabited`, then its domain is `Unique`.

## Implementation details

The typeclass `Unique α` is implemented as a type,
rather than a `Prop`-valued predicate,
for good definitional properties of the default term.
-/

@[expose] public section

universe u v w

-- Don't generate injectivity lemmas, which the `simpNF` linter will complain about.

namespace Unique

section

variable {α : Sort*} [Unique α]

-- see Note [lower instance priority]

-- see Note [lower instance priority]

end

variable {α : Sort*}

end Unique

variable {α : Sort*}

namespace Function

variable {β : Sort*} {f : α → β}

end Function

section Pi

variable {ι : Sort*} {α : ι → Sort*}

end Pi

-- TODO: Mario turned this off as a simp lemma in Batteries, wanting to profile it.

namespace Option

end Option

section Subtype

@[simp]
theorem Subtype.coe_default_eq (y : α) : ↑(default : { x : α // x = y }) = y := rfl

@[simp]
theorem Subtype.coe_default_eq' (y : α) : ↑(default : { x : α // y = x }) = y := rfl

end Subtype
