/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.Data.Subtype
public import Mathlib.Logic.Function.Basic
public import Mathlib.Tactic.Simps
import Mathlib.Tactic.AdaptationNote

/- Declarations of `Mathlib.Data.Subtype` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Subtypes

This file provides basic API for subtypes, which are defined in core.

A subtype is a type made from restricting another type, say `α`, to its elements that satisfy some
predicate, say `p : α → Prop`. Specifically, it is the type of pairs `⟨val, property⟩` where
`val : α` and `property : p val`. It is denoted `Subtype p` and notation `{val : α // p val}` is
available.

A subtype has a natural coercion to the parent type, by coercing `⟨val, property⟩` to `val`. As
such, subtypes can be thought of as bundled sets, the difference being that elements of a set are
still of type `α` while elements of a subtype aren't.
-/

@[expose] public section

open Function

namespace Subtype

variable {α β γ : Sort*} {p q : α → Prop}

@[simp]
theorem val_comp_map {q : β → Prop} {f : α → β} (h : ∀ a, p a → q (f a)) :
    val ∘ map f h = f ∘ val :=
  rfl

variable [Setoid α]

end Subtype

namespace Subtype

variable {α : Type*}

end Subtype
