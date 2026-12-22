/-
Copyright (c) 2020 Kyle Miller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Miller

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.Data.Sym.Sym2
public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Sym.Basic
public import Mathlib.Data.Sym.Sym2.Init
public import Backport.Patch.Mathlib.Algebra.Group.Prod
public import Backport.Patch.Mathlib.Basic.Unique
public import Backport.Patch.Mathlib.Data.Subtype
public import Backport.Patch.Mathlib.Logic.Equiv.Prod
public import Backport.Patch.Mathlib.Logic.Equiv.Set
public import Backport.Patch.Mathlib.Order.Hom.Basic
public import Backport.Patch.Mathlib.Order.RelIso.Basic
public import Backport.Patch.Mathlib.Order.Setoid.Basic

/- Declarations of `Mathlib.Data.Sym.Sym2` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


/-!
# The symmetric square

This file defines the symmetric square, which is `α × α` modulo
swapping.  This is also known as the type of unordered pairs.

More generally, the symmetric square is the second symmetric power
(see `Data.Sym.Basic`). The equivalence is `Sym2.equivSym`.

From the point of view that an unordered pair is equivalent to a
multiset of cardinality two (see `Sym2.equivMultiset`), there is a
`Mem` instance `Sym2.Mem`, which is a `Prop`-valued membership
test.  Given `h : a ∈ z` for `z : Sym2 α`, then `Mem.other h` is the other
element of the pair, defined using `Classical.choice`.  If `α` has
decidable equality, then `h.other'` computably gives the other element.

The universal property of `Sym2` is provided as `Sym2.lift`, which
states that functions from `Sym2 α` are equivalent to symmetric
two-argument functions from `α`.

Recall that an undirected graph (allowing self loops, but no multiple
edges) is equivalent to a symmetric relation on the vertex type `α`.
Given a symmetric relation on `α`, the corresponding edge set is
constructed by `Sym2.fromRel` which is a special case of `Sym2.lift`.

## Notation

The element `Sym2.mk (a, b)` can be written as `s(a, b)` for short.

We use the term "fiber" in names to refer to preimages of singleton sets, such as `f ⁻¹' {x}` or
`{ a // f a = b }`.

## Tags

symmetric square, unordered pairs, symmetric powers
-/

@[expose] public section

open List (Vector)
open Finset Function Sym

universe u

variable {α β γ : Type*}

namespace Sym2

end Sym2

namespace Sym2

section Membership
variable {x : α}

end Membership

@[simp]
lemma attachWith_mk {P : α → Prop} (a b : α) (h : ∀ x ∈ s(a, b), P x) :
    s(a, b).attachWith h = s(⟨a, h a <| mem_mk_left ..⟩, ⟨b, h b <| mem_mk_right ..⟩) :=
  rfl

variable {z : Sym2 α} {f : α → β}

section Relations

variable {r r₁ r₂ : α → α → Prop}

end Relations


section ToFinset

variable [DecidableEq α]

end ToFinset

section SymEquiv

attribute [local instance] List.Vector.Perm.isSetoid

end SymEquiv

section Decidable

section
attribute [local instance] Sym2.Rel.setoid

end

end Decidable

-- TODO: use a sort order if available, https://github.com/leanprover-community/mathlib/issues/18166

end Sym2

namespace Set

open Sym2

variable {s : Set α}

end Set
