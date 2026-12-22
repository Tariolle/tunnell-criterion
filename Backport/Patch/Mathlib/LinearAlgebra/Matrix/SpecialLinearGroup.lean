/-
Copyright (c) 2020 Anne Baanen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anne Baanen, Wen Yang, Nicola Falciola

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Data.Fintype.Parity
public import Mathlib.LinearAlgebra.Matrix.Action
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Backport.Patch.Mathlib.Algebra.Algebra.Hom
public import Backport.Patch.Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Backport.Patch.Mathlib.Algebra.FreeMonoid.Basic
public import Backport.Patch.Mathlib.Algebra.Group.Prod
public import Backport.Patch.Mathlib.Algebra.MonoidAlgebra.Defs
public import Backport.Patch.Mathlib.Algebra.Order.Group.Action
public import Backport.Patch.Mathlib.Algebra.Order.Hom.MonoidWithZero
public import Backport.Patch.Mathlib.Algebra.Polynomial.Basic
public import Backport.Patch.Mathlib.Algebra.Polynomial.Coeff
public import Backport.Patch.Mathlib.Algebra.Polynomial.Degree.Operations
public import Backport.Patch.Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Backport.Patch.Mathlib.Algebra.Ring.Equiv
public import Backport.Patch.Mathlib.Algebra.Ring.GeomSum
public import Backport.Patch.Mathlib.Algebra.Ring.Parity
public import Backport.Patch.Mathlib.Algebra.Ring.Prod
public import Backport.Patch.Mathlib.Algebra.Ring.Subsemiring.Basic
public import Backport.Patch.Mathlib.Algebra.Ring.Subsemiring.Defs
public import Backport.Patch.Mathlib.Algebra.Star.Module
public import Backport.Patch.Mathlib.Algebra.Star.StarAlgHom
public import Backport.Patch.Mathlib.Basic.Unique
public import Backport.Patch.Mathlib.Data.Matrix.Basic
public import Backport.Patch.Mathlib.Data.Subtype
public import Backport.Patch.Mathlib.Data.Sym.Sym2
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.GroupTheory.Subgroup.Simple
public import Backport.Patch.Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.Defs
public import Backport.Patch.Mathlib.LinearAlgebra.Pi
public import Backport.Patch.Mathlib.LinearAlgebra.Prod
public import Backport.Patch.Mathlib.Logic.Equiv.Prod
public import Backport.Patch.Mathlib.Logic.Equiv.Set
public import Backport.Patch.Mathlib.Order.Fin.Basic
public import Backport.Patch.Mathlib.Order.Hom.Basic
public import Backport.Patch.Mathlib.Order.RelIso.Basic
public import Backport.Patch.Mathlib.Order.Setoid.Basic
public import Backport.Patch.Mathlib.RingTheory.Ideal.Maps
public import Backport.Patch.Mathlib.RingTheory.Localization.FractionRing
public import Backport.Patch.Mathlib.SetTheory.Cardinal.Finite

/- Declarations of `Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


/-!
# The Special Linear group $SL(n, R)$

This file defines the elements of the Special Linear group `SpecialLinearGroup n R`, consisting
of all square `R`-matrices with determinant `1` on the fintype `n` by `n`.  In addition, we define
the group structure on `SpecialLinearGroup n R` and the embedding into the general linear group
`GeneralLinearGroup R (n → R)`.

## Main definitions

* `Matrix.SpecialLinearGroup` is the type of matrices with determinant 1
* `Matrix.SpecialLinearGroup.group` gives the group structure (under multiplication)
* `Matrix.SpecialLinearGroup.toGL` is the embedding `SLₙ(R) → GLₙ(R)`

## Notation

For `m : ℕ`, we introduce the notation `SL(m,R)` for the special linear group on the fintype
`n = Fin m`, in the scope `MatrixGroups`.

## Implementation notes
The inverse operation in the `SpecialLinearGroup` is defined to be the adjugate
matrix, so that `SpecialLinearGroup n R` has a group structure for all `CommRing R`.

We define the elements of `SpecialLinearGroup` to be matrices, since we need to
compute their determinant. This is in contrast with `GeneralLinearGroup R M`,
which consists of invertible `R`-linear maps on `M`.

We provide `Matrix.SpecialLinearGroup.hasCoeToFun` for convenience, but do not state any
lemmas about it, and use `Matrix.SpecialLinearGroup.coeFn_eq_coe` to eliminate it `⇑` in favor
of a regular `↑` coercion.

## References

* https://en.wikipedia.org/wiki/Special_linear_group

## Tags

matrix group, group, matrix inverse
-/

@[expose] public section

namespace Matrix

universe u v

open LinearMap

section

variable (n : Type u) [DecidableEq n] [Fintype n] (R : Type v) [CommRing R]

end

namespace SpecialLinearGroup

variable {n : Type u} [DecidableEq n] [Fintype n] {R : Type v} [CommRing R]


section CoeLemmas

variable (A B : SpecialLinearGroup n R)

/-- Make a `A : SpecialLinearGroup n R` from `A : Matrix n n R ` such that `det A = 1`.

Use this definition instead of `(⟨A, h⟩ : SpecialLinearGroup n R)`. -/
protected def mk (A : Matrix n n R) (h : det A = 1) : SpecialLinearGroup n R := ⟨A, h⟩

end CoeLemmas

variable {S T : Type*} [CommRing S] [CommRing T]

@[simp] lemma map_comp_map (f : R →+* S) (g : S →+* T) :
    (map (n := n) g).comp (map f) = map (g.comp f) := rfl

@[simp] lemma map_id : map (.id R) = .id (SpecialLinearGroup n R) := rfl

section Equiv

variable (n) (e : R ≃+* S) (g : S ≃+* T)

/-- The equivalence between `SL n R` and `SL n S` given by `f : R ≃+* S`. -/
def mapEquiv : SpecialLinearGroup n R ≃* SpecialLinearGroup n S where
  toFun := map e
  invFun := map e.symm
  left_inv A := by ext; simp
  right_inv A := by ext; simp
  map_mul' := map_mul _

@[simp] lemma toMonoidHom_mapEquiv :
    (mapEquiv n e : SpecialLinearGroup n R →* SpecialLinearGroup n S) = map e := rfl

end Equiv

section Reindex

variable (R) {m o : Type*} [DecidableEq m] [Fintype m] [DecidableEq o] [Fintype o]

end Reindex

section Prod

variable (n R S)

end Prod

section Pi

variable (n) {ι : Type*} (R : ι → Type*) [Π i, CommRing (R i)]

end Pi

section center

open Subgroup

end center


section Neg

variable [Fact (Even (Fintype.card n))]

end Neg

section SpecialCases

open scoped MatrixGroups

end SpecialCases

end SpecialLinearGroup

end Matrix

namespace IsCoprime

open Matrix SpecialLinearGroup

open scoped MatrixGroups

variable {R : Type*} [CommRing R]

end IsCoprime

namespace Matrix

section Action

variable {F : Type*} [CommRing F] {ι : Type*} [DecidableEq ι] [Fintype ι]

end Action

section transvection

variable {ι F : Type*} [DecidableEq ι] [Fintype ι] [CommRing F]

namespace SpecialLinearGroup

end SpecialLinearGroup

namespace TransvectionStruct

end TransvectionStruct

end transvection

section SL2

variable {F : Type*} [Field F]

open scoped MatrixGroups

namespace SpecialLinearGroup

section induction

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

end induction

end SpecialLinearGroup

open Matrix.SpecialLinearGroup
open scoped commutatorElement

end SL2

end Matrix

namespace ModularGroup

open scoped MatrixGroups

open Matrix Matrix.SpecialLinearGroup

end ModularGroup
