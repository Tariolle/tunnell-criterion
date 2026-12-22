/-
Copyright (c) 2019 Kevin Buzzard. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kevin Buzzard

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.Data.EReal.Inv
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Basic.ENNReal.Inv
public import Backport.Patch.Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Backport.Patch.Mathlib.Algebra.Group.Prod
public import Backport.Patch.Mathlib.Algebra.Ring.Equiv
public import Backport.Patch.Mathlib.Algebra.Ring.Parity
public import Backport.Patch.Mathlib.Basic.Unique
public import Backport.Patch.Mathlib.Data.EReal.Basic
public import Backport.Patch.Mathlib.Data.Subtype
public import Backport.Patch.Mathlib.Logic.Equiv.Prod
public import Backport.Patch.Mathlib.Logic.Equiv.Set
public import Backport.Patch.Mathlib.Order.Fin.Basic
public import Backport.Patch.Mathlib.Order.Hom.Basic
public import Backport.Patch.Mathlib.Order.RelIso.Basic
public import Backport.Patch.Mathlib.Order.Setoid.Basic

/- Declarations of `Mathlib.Data.EReal.Inv` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


/-!
# Absolute value, sign, inversion and division on extended real numbers

This file defines an absolute value and sign function on `EReal` and uses them to provide a
`CommMonoidWithZero` instance, based on the absolute value and sign characterising all `EReal`s.
Then it defines the inverse of an `EReal` as `⊤⁻¹ = ⊥⁻¹ = 0`, which leads to a
`DivInvMonoid` instance and division.
-/

@[expose] public section

open ENNReal Set SignType

noncomputable section

namespace EReal

-- TODO: use `Real.nnabs` for the case `(x : ℝ)`

open SignType (sign)

lemma div_eq_top_iff {a b : EReal} :
    a / b = ⊤ ↔ (a = ⊥ ∧ b < 0 ∧ b ≠ ⊥) ∨ (a = ⊤ ∧ 0 < b ∧ b ≠ ⊤) := by
  have hpos : 0 < b⁻¹ ↔ 0 < b ∧ b ≠ ⊤ := by
    grind [inv_nonpos_of_nonpos, inv_top, inv_pos_of_pos_ne_top]
  have hneg : b⁻¹ < 0 ↔ b < 0 ∧ b ≠ ⊥ := by
    grind [inv_nonneg_of_nonneg, inv_bot, inv_neg_of_neg_ne_bot]
  simp [div_eq_mul_inv, mul_eq_top, hpos, hneg, (bot_lt_inv b).ne', (inv_lt_top b).ne]

variable {a b c : EReal}

end EReal

namespace Mathlib.Meta.Positivity

open Lean Qq

end Mathlib.Meta.Positivity
