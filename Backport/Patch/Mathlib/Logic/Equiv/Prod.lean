/-
Copyright (c) 2015 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Mario Carneiro

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Tactic.Contrapose
public import Mathlib.Util.CompileInductive
public import Backport.Patch.Mathlib.Basic.Unique
public import Backport.Patch.Mathlib.Data.Subtype

/- Declarations of `Mathlib.Logic.Equiv.Prod` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


/-!
# Equivalence between product types

In this file we continue the work on equivalences begun in `Mathlib/Logic/Equiv/Defs.lean`,
focusing on product types.

## Main definitions

  - `Equiv.prodCongr ea eb : α₁ × β₁ ≃ α₂ × β₂`: combine two equivalences `ea : α₁ ≃ α₂` and
    `eb : β₁ ≃ β₂` using `Prod.map`.

## Tags

equivalence, congruence, bijective map
-/

@[expose] public section

open Function

universe u

-- Unless required to be `Type*`, all variables in this file are `Sort*`
variable {α α₁ α₂ β β₁ β₂ γ δ : Sort*}

namespace Equiv

@[simp]
lemma prodCongr_refl_refl {α β} : prodCongr (.refl α) (.refl β) = .refl (α × β) := rfl

@[simp]
lemma prodCongr_trans_prodCongr {α₁ α₂ α₃ β₁ β₂ β₃} (e₁ : α₁ ≃ α₂) (e₂ : β₁ ≃ β₂)
    (e₁' : α₂ ≃ α₃) (e₂' : β₂ ≃ β₃) :
    (prodCongr e₁ e₂).trans (prodCongr e₁' e₂') = prodCongr (e₁.trans e₁') (e₂.trans e₂') := rfl

@[simp]
theorem prodComm_trans_prodComm (α β) : (prodComm α β).trans (prodComm β α) = .refl _ := rfl

section

section Unique
variable {α β : Type*} [Unique β]

@[simp]
lemma prodComm_trans_prodUnique : (prodComm β α).trans (prodUnique α β) = uniqueProd α β := rfl

@[simp]
lemma prodComm_trans_uniqueProd : (prodComm α β).trans (uniqueProd α β) = prodUnique α β := rfl

@[simp]
lemma symm_prodUnique_trans_prodComm :
    (prodUnique α β).symm.trans (prodComm α β) = (uniqueProd α β).symm := rfl

@[simp]
lemma symm_uniqueProd_trans_prodComm :
    (uniqueProd α β).symm.trans (prodComm β α) = (prodUnique α β).symm := rfl

end Unique

end

section prodCongr

variable {α₁ α₂ β₁ β₂ : Type*} (e : α₁ → β₁ ≃ β₂)

end prodCongr

namespace Perm

variable {α₁ β₁ : Type*} [DecidableEq α₁] (a : α₁) (e : Perm β₁)

end Perm

section

open Sum

end

section

open Subtype

end

end Equiv

section

variable {α β : Type*} (a : α) (b : β)

end
