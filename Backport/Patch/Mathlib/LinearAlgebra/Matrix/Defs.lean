/-
Copyright (c) 2018 Ellen Arlt. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ellen Arlt, Blair Shi, Sean Leather, Mario Carneiro, Johan Commelin, Lu-Ming Zhang

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Basic.Nontrivial.Basic
public import Mathlib.Tactic.Attr.Core
public import Backport.Patch.Mathlib.Algebra.Ring.Equiv
public import Backport.Patch.Mathlib.Algebra.Ring.Parity
public import Backport.Patch.Mathlib.Basic.Unique
public import Backport.Patch.Mathlib.Data.Subtype
public import Backport.Patch.Mathlib.Logic.Equiv.Prod
public import Backport.Patch.Mathlib.Logic.Equiv.Set

/- Declarations of `Mathlib.LinearAlgebra.Matrix.Defs` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


/-!
# Matrices

This file defines basic properties of matrices up to the module structure.

Matrices with rows indexed by `m`, columns indexed by `n`, and entries of type `α` are represented
with `Matrix m n α`. For the typical approach of counting rows and columns,
`Matrix (Fin m) (Fin n) α` can be used.

## Main definitions

* `Matrix.transpose`: transpose of a matrix, turning rows into columns and vice versa
* `Matrix.submatrix`: take a submatrix by reindexing rows and columns
* `Matrix.module`: matrices are a module over the ring of entries
* `Set.matrix`: set of matrices with entries in a given set

## Notation

The scope `Matrix` gives the following notation:

* `ᵀ` for `Matrix.transpose`

See `Mathlib/LinearAlgebra/Matrix/ConjTranspose.lean` for

* `ᴴ` for `Matrix.conjTranspose`

## Implementation notes

For convenience, `Matrix m n α` is defined as `m → n → α`, as this allows elements of the matrix
to be accessed with `A i j`. However, it is not advisable to _construct_ matrices using terms of the
form `fun i j ↦ _` or even `(fun i j ↦ _ : Matrix m n α)`, as these are not recognized by Lean
as having the right type. Instead, `Matrix.of` should be used.
-/

@[expose] public section

universe u u' v w

variable {l m n o : Type*}
variable {R : Type*} {S : Type*} {α : Type v} {β : Type w} {γ : Type*}

namespace Matrix

section Ext

variable {M N : Matrix m n α}

end Ext

-- TODO: set as an equation lemma for `transpose`, see https://github.com/leanprover-community/mathlib4/pull/3024


@[simp]
theorem transpose_of (f : m → n → α) : (of f)ᵀ = of (Function.swap f) :=
  rfl

end Matrix

open Matrix

namespace Matrix


section RowCol

@[simp]
theorem col_of (f : m → n → α) : (of f).col = Function.swap f := rfl

section
variable (m n α)

/-- `Matrix.row` as an `Equiv` -/
def rowEquiv : Matrix m n α ≃ (m → n → α) := of.symm

end


@[simp]
theorem row_zero [Zero α] : (0 : Matrix m n α).row = 0 := rfl

@[simp]
theorem col_zero [Zero α] : (0 : Matrix m n α).col = 0 := rfl

@[simp]
theorem row_add [Add α] (A B : Matrix m n α) : (A + B).row = A.row + B.row := rfl

@[simp]
theorem col_add [Add α] (A B : Matrix m n α) : (A + B).col = A.col + B.col := rfl

@[simp]
theorem row_sub [Sub α] (A B : Matrix m n α) : (A - B).row = A.row - B.row := rfl

@[simp]
theorem col_sub [Sub α] (A B : Matrix m n α) : (A - B).col = A.col - B.col := rfl

@[simp]
theorem row_neg [Neg α] (M : Matrix m n α) : (-M).row = -M.row := rfl

@[simp]
theorem col_neg [Neg α] (M : Matrix m n α) : (-M).col = -M.col := rfl

@[simp]
theorem row_smul [SMul R α] (r : R) (M : Matrix m n α) : (r • M).row = r • M.row := rfl

@[simp]
theorem col_smul [SMul R α] (r : R) (M : Matrix m n α) : (r • M).col = r • M.col := rfl

end RowCol

end Matrix

namespace Set

end Set

namespace Matrix

variable {S : Set α}

end Matrix
