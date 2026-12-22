/-
Copyright (c) 2019 Kevin Buzzard. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kevin Buzzard

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Basic.ENNReal.Operations
public import Mathlib.Order.Hom.WithTopBot
public import Backport.Patch.Mathlib.Algebra.Group.Prod
public import Backport.Patch.Mathlib.Algebra.Ring.Equiv
public import Backport.Patch.Mathlib.Algebra.Ring.Parity
public import Backport.Patch.Mathlib.Basic.Unique
public import Backport.Patch.Mathlib.Data.Subtype
public import Backport.Patch.Mathlib.Logic.Equiv.Prod
public import Backport.Patch.Mathlib.Logic.Equiv.Set
public import Backport.Patch.Mathlib.Order.Hom.Basic
public import Backport.Patch.Mathlib.Order.RelIso.Basic
public import Backport.Patch.Mathlib.Order.Setoid.Basic

/- Declarations of `Mathlib.Data.EReal.Basic` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


/-!
# The extended real numbers

This file defines `EReal`, `ℝ` with a top element `⊤` and a bottom element `⊥`, implemented as
`WithBot (WithTop ℝ)`.

`EReal` is a `CompleteLinearOrder`, deduced by typeclass inference from the fact that
`WithBot (WithTop L)` completes a conditionally complete linear order `L`.

Coercions from `ℝ` (called `coe` in lemmas) and from `ℝ≥0∞` (`coe_ennreal`) are registered
and their basic properties proved. The latter takes up most of the rest of this file.

## Tags

real, ereal, complete lattice
-/

@[expose] public section

open Function ENNReal NNReal Set

noncomputable section

namespace EReal

@[simp] lemma _root_.ENNReal.toEReal_natCast (n : ℕ) : ((n : ℝ≥0∞) : EReal) = n := rfl

@[simp, norm_cast] lemma _root_.ENNReal.toEReal_zero : ((0 : ℝ≥0∞) : EReal) = 0 := rfl
@[simp, norm_cast] lemma _root_.ENNReal.toEReal_one : ((1 : ℝ≥0∞) : EReal) = 1 := rfl

/-- The additive homomorphism from `ℝ` to `EReal`. -/
def _root_.Real.toERealAddHom : ℝ →+ EReal where
  toFun := Real.toEReal
  map_zero' := coe_zero
  map_add' := coe_add

@[simp] lemma _root_.Real.coe_toERealAddHom : ⇑Real.toERealAddHom = Real.toEReal := rfl

-- `coe_mul` moved up

end EReal

namespace Mathlib.Meta.Positivity

open Lean Meta Qq Function

end Mathlib.Meta.Positivity
