/-
Copyright (c) 2019 Simon Hudon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Simon Hudon, Yury Kudryashov

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Defs
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Data.List.Basic
public import Mathlib.Util.CompileInductive
public import Backport.Patch.Mathlib.Basic.Unique
public import Backport.Patch.Mathlib.Data.Subtype

/- Declarations of `Mathlib.Algebra.FreeMonoid.Basic` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


/-!
# Free monoid over a given alphabet

## Main definitions

* `FreeMonoid α`: free monoid over alphabet `α`; defined as a one-field structure around `List α`
  with multiplication given by `(++)`.
* `FreeMonoid.of`: embedding `α → FreeMonoid α` sending each element `x` to `[x]`;
* `FreeMonoid.lift`: natural equivalence between `α → M` and `FreeMonoid α →* M`
* `FreeMonoid.map`: embedding of `α → β` into `FreeMonoid α →* FreeMonoid β` given by `List.map`.
-/

@[expose] public section

variable {α : Type*} {β : Type*} {γ : Type*} {M : Type*} [Monoid M] {N : Type*} [Monoid N]

attribute [to_additive existing] FreeMonoid

namespace FreeMonoid

section Length
variable {a : FreeMonoid α}

end Length

section Mem
variable {m : α}

end Mem


section Map
variable {f : α → β} {a b : FreeMonoid α}

end Map


section IsomorphicTypes

variable {α β : Type*}

@[to_additive (attr := simp)]
lemma symm_freeMonoidCongr (e : α ≃ β) : (freeMonoidCongr e).symm = freeMonoidCongr e.symm := rfl

end IsomorphicTypes

end FreeMonoid
