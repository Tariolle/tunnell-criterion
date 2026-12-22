/-
Copyright (c) 2025 Kenny Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yunzhou Xie, Kenny Lau, Jiayang Hong

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Defs
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Backport.Patch.Mathlib.Algebra.Algebra.Hom
public import Backport.Patch.Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Backport.Patch.Mathlib.Algebra.FreeMonoid.Basic
public import Backport.Patch.Mathlib.Algebra.Group.Prod
public import Backport.Patch.Mathlib.Algebra.MonoidAlgebra.Defs
public import Backport.Patch.Mathlib.Algebra.Order.Group.Action
public import Backport.Patch.Mathlib.Algebra.Order.Hom.MonoidWithZero
public import Backport.Patch.Mathlib.Algebra.Ring.Equiv
public import Backport.Patch.Mathlib.Algebra.Ring.Parity
public import Backport.Patch.Mathlib.Algebra.Ring.Prod
public import Backport.Patch.Mathlib.Algebra.Ring.Subsemiring.Basic
public import Backport.Patch.Mathlib.Algebra.Ring.Subsemiring.Defs
public import Backport.Patch.Mathlib.Basic.Unique
public import Backport.Patch.Mathlib.Data.Matrix.Basic
public import Backport.Patch.Mathlib.Data.Subtype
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
public import Backport.Patch.Mathlib.SetTheory.Cardinal.Finite
public import Backport.Patch.Mathlib.SetTheory.Ordinal.Arithmetic

/- Declarations of `Mathlib.Algebra.QuadraticAlgebra.Defs` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


/-!
# Quadratic Algebra

In this file we define the quadratic algebra `QuadraticAlgebra R a b` over a commutative ring `R`,
and define some algebraic structures on it.

## Main definitions

* `QuadraticAlgebra R a b`:
  [Bourbaki, *Algebra I*][bourbaki1989] with coefficients `a`, `b` in `R`.

## Implementation notes

The canonical way of writing an element `r` of `R` in `QuadraticAlgebra R a b` is
`QuadraticAlgebra.C r` (or `algebraMap R _ r` when `R` is a commutative ring), rather than `⟨r, 0⟩`.

## Tags

Quadratic algebra, quadratic extension
-/

@[expose] public section

universe u

variable {R : Type*}
namespace QuadraticAlgebra

variable {S T : Type*} {a b} (r : R) (x y : QuadraticAlgebra R a b)

section Zero
variable [Zero R]

@[simp]
theorem mk_zero_eq_C (r : R) : (⟨r, 0⟩ : QuadraticAlgebra R a b) = .C r := rfl

section One
variable [One R]

end One

end Zero

section Add
variable [Add R]

end Add

section AddZeroClass
variable [AddZeroClass R]

end AddZeroClass

section Neg
variable [Neg R]

end Neg


section Mul
variable [Mul R] [Add R]

end Mul

section SMul
variable [SMul S R] [SMul T R] (s : S)

end SMul


section AddCommMonoidWithOne
variable [AddCommMonoidWithOne R]

end AddCommMonoidWithOne

section AddCommGroupWithOne
variable [AddCommGroupWithOne R]

end AddCommGroupWithOne

section NonUnitalNonAssocSemiring
variable [NonUnitalNonAssocSemiring R]

end NonUnitalNonAssocSemiring

section NonAssocSemiring
variable [NonAssocSemiring R]

end NonAssocSemiring

section Semiring
variable (a b) [Semiring R]

end Semiring

section CommSemiring
variable [CommSemiring R]

end CommSemiring

section CommRing

variable [CommRing R]

end CommRing

end QuadraticAlgebra
