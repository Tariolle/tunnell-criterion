/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro, Floris van Doorn, Violeta Hernández Palacios

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Mathlib.Algebra.GroupWithZero.Divisibility
public import Mathlib.Data.Nat.SuccPred
public import Mathlib.SetTheory.Ordinal.Basic
public import Backport.Patch.Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Backport.Patch.Mathlib.Algebra.Group.Prod
public import Backport.Patch.Mathlib.Algebra.Ring.Parity
public import Backport.Patch.Mathlib.Basic.Unique
public import Backport.Patch.Mathlib.Data.Subtype
public import Backport.Patch.Mathlib.Logic.Equiv.Prod
public import Backport.Patch.Mathlib.Logic.Equiv.Set
public import Backport.Patch.Mathlib.Order.Fin.Basic
public import Backport.Patch.Mathlib.Order.Hom.Basic
public import Backport.Patch.Mathlib.Order.RelIso.Basic
public import Backport.Patch.Mathlib.Order.Setoid.Basic

/- Declarations of `Mathlib.SetTheory.Ordinal.Arithmetic` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


/-!
# Ordinal arithmetic

Ordinals have an addition (corresponding to the disjoint union) that turns them into an additive
monoid, and a multiplication (corresponding to the lexicographic order on the product) that turns
them into a monoid. One can also define (truncated) subtraction and division operators.

Ordinal powers and logarithms are defined in `Mathlib.SetTheory.Ordinal.Exponential`.

## Main definitions and results

* `a + b` is the order type of the lexicographic sum `a ⊕ₗ b`.
* `a - b` is the unique ordinal `c` such that `b + c = a`, when `b ≤ a`.
* `a * b` is the order type of the lexicographic product `b ×ₗ a`.
* `a / b` is the ordinal `q` such that `a = b * q + r` with `r < b`. We also define the
  divisibility predicate, and a modulo operation.
* `limitRecOn` is limit recursion on ordinals, i.e. well-founded recursion separating out the zero,
  successor, and limit cases.

We discuss the properties of casts of natural numbers of and of `ω` with respect to these
operations.

Note that some basic functions and properties of ordinals have been generalized to other orders, and
exist on other files:

* `Order.succ o = o + 1` is the successor of `o`.
* `Order.IsSuccLimit o`: an ordinal is a limit ordinal if it is neither `0` nor a successor.
* `Order.IsNormal`: a function `f : Ordinal → Ordinal` is normal if it is strictly increasing and
  order-continuous, i.e., the image `f o` of a limit ordinal `o` is the supremum of `f a`
  for `a < o`.

Various other basic arithmetic results are given in `Principal.lean` instead.
-/

@[expose] public noncomputable section

open Function Cardinal Set Equiv Order

universe u v w

namespace Ordinal

variable {α β γ : Type*} {r : α → α → Prop} {s : β → β → Prop} {t : γ → γ → Prop}

-- TODO: fix precedence of `typeLT` so that `typeLT β * typeLT α` parses correctly
@[simp]
theorem type_lt_prod_lex {α β : Type u} [LinearOrder α] [LinearOrder β]
    [WellFoundedLT α] [WellFoundedLT β] : typeLT (α ×ₗ β) = (typeLT β) * (typeLT α) :=
  rfl

open Ordinal

end Ordinal

namespace Cardinal

open Ordinal

-- TODO: deprecate in favor of `isSuccPrelimit_type_lt_iff`

end Cardinal
