/-
Copyright (c) 2026 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Tactic.ComputeDegree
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
public import Backport.Patch.Mathlib.Algebra.QuadraticAlgebra.Basic
public import Backport.Patch.Mathlib.Algebra.QuadraticAlgebra.Defs
public import Backport.Patch.Mathlib.Algebra.Ring.Equiv
public import Backport.Patch.Mathlib.Algebra.Ring.GeomSum
public import Backport.Patch.Mathlib.Algebra.Ring.Parity
public import Backport.Patch.Mathlib.Algebra.Ring.Prod
public import Backport.Patch.Mathlib.Algebra.Ring.Subsemiring.Basic
public import Backport.Patch.Mathlib.Algebra.Ring.Subsemiring.Defs
public import Backport.Patch.Mathlib.Algebra.Squarefree.Basic
public import Backport.Patch.Mathlib.Algebra.Star.Module
public import Backport.Patch.Mathlib.Algebra.Star.MonoidHom
public import Backport.Patch.Mathlib.Algebra.Star.StarAlgHom
public import Backport.Patch.Mathlib.Basic.Unique
public import Backport.Patch.Mathlib.Data.Matrix.Basic
public import Backport.Patch.Mathlib.Data.Subtype
public import Backport.Patch.Mathlib.Data.Sym.Sym2
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.Constructions
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.Defs
public import Backport.Patch.Mathlib.LinearAlgebra.Pi
public import Backport.Patch.Mathlib.LinearAlgebra.Prod
public import Backport.Patch.Mathlib.LinearAlgebra.TensorProduct.Tower
public import Backport.Patch.Mathlib.Logic.Equiv.Prod
public import Backport.Patch.Mathlib.Logic.Equiv.Set
public import Backport.Patch.Mathlib.Order.Fin.Basic
public import Backport.Patch.Mathlib.Order.Hom.Basic
public import Backport.Patch.Mathlib.Order.RelIso.Basic
public import Backport.Patch.Mathlib.Order.Setoid.Basic
public import Backport.Patch.Mathlib.RingTheory.Ideal.Maps
public import Backport.Patch.Mathlib.RingTheory.Ideal.Quotient.Operations
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Backport.Patch.Mathlib.RingTheory.Localization.FractionRing
public import Backport.Patch.Mathlib.SetTheory.Cardinal.Finite
public import Backport.Patch.Mathlib.SetTheory.Ordinal.Arithmetic

/- Declarations of `Mathlib.Algebra.QuadraticAlgebra.Integral` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


/-!
# Integral elements of quadratic algebras

Let `R` be a commutative ring and `K` a commutative `R`-algebra in which `R` is integrally closed
(for instance an integrally closed domain and its fraction field). We characterize the elements of
`QuadraticAlgebra K a b` that are integral over `R`.

## Main results

* `QuadraticAlgebra.isIntegral_omega`: when `a` and `b` lie in `R`, the generator `ω` is
  integral over `R`.
* `QuadraticAlgebra.re_mem_range_of_im_mem_range`: if `a` and `b` lie in `R`, `z` is integral over
  `R` and `z.im` lies in `R`, then `z.re` also lies in `R`.
* `QuadraticAlgebra.isIntegral_iff`: an element of `QuadraticAlgebra K a b` is integral over `R`
  iff its trace and its norm lie in `R`.
-/

public section

namespace QuadraticAlgebra

variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K] {a b : K}
  {z : QuadraticAlgebra K a b}

@[simp]
theorem isIntegral_star_iff :
    IsIntegral R (star z) ↔ IsIntegral R z :=
  isIntegral_algEquiv (starAlgEquiv.restrictScalars R) (x := z)

variable [IsIntegrallyClosedIn R K]

/-- The trace of an element integral over `R` lies in `R`. -/
theorem trace_mem_range_of_isIntegral (hz : IsIntegral R z) :
    trace z ∈ Set.range (algebraMap R K) :=
  IsIntegrallyClosedIn.isIntegral_iff.mp <|
    (algebraMap_trace_eq_add_star z ▸ hz.add (isIntegral_star_iff.mpr hz)).tower_bot
      algebraMap_injective

/-- The norm of an element integral over `R` lies in `R`. -/
theorem norm_mem_range_of_isIntegral (hz : IsIntegral R z) :
    norm z ∈ Set.range (algebraMap R K) :=
  IsIntegrallyClosedIn.isIntegral_iff.mp <|
    (algebraMap_norm_eq_mul_star z ▸ hz.mul (isIntegral_star_iff.mpr hz)).tower_bot
      algebraMap_injective

end QuadraticAlgebra
