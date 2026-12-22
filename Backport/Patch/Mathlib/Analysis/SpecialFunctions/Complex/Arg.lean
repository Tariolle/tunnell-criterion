/-
Copyright (c) 2018 Chris Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Hughes, Abhimanyu Pallavi Sudhir, Jean Lo, Calle Sönne, Benjamin Davidson

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Backport.Patch.Mathlib.Algebra.Algebra.Hom
public import Backport.Patch.Mathlib.Algebra.Algebra.Unitization
public import Backport.Patch.Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Backport.Patch.Mathlib.Algebra.FreeMonoid.Basic
public import Backport.Patch.Mathlib.Algebra.Group.Prod
public import Backport.Patch.Mathlib.Algebra.MonoidAlgebra.Defs
public import Backport.Patch.Mathlib.Algebra.Order.Group.Action
public import Backport.Patch.Mathlib.Algebra.Order.Hom.MonoidWithZero
public import Backport.Patch.Mathlib.Algebra.Polynomial.Basic
public import Backport.Patch.Mathlib.Algebra.Ring.Equiv
public import Backport.Patch.Mathlib.Algebra.Ring.GeomSum
public import Backport.Patch.Mathlib.Algebra.Ring.Parity
public import Backport.Patch.Mathlib.Algebra.Ring.Prod
public import Backport.Patch.Mathlib.Algebra.Ring.Subsemiring.Basic
public import Backport.Patch.Mathlib.Algebra.Ring.Subsemiring.Defs
public import Backport.Patch.Mathlib.Algebra.Star.Module
public import Backport.Patch.Mathlib.Algebra.Star.MonoidHom
public import Backport.Patch.Mathlib.Algebra.Star.StarAlgHom
public import Backport.Patch.Mathlib.Analysis.Asymptotics.Lemmas
public import Backport.Patch.Mathlib.Analysis.Complex.Exponential
public import Backport.Patch.Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Backport.Patch.Mathlib.Basic.Unique
public import Backport.Patch.Mathlib.Data.EReal.Basic
public import Backport.Patch.Mathlib.Data.EReal.Inv
public import Backport.Patch.Mathlib.Data.Matrix.Basic
public import Backport.Patch.Mathlib.Data.Subtype
public import Backport.Patch.Mathlib.GroupTheory.Index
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
public import Backport.Patch.Mathlib.RingTheory.Ideal.Quotient.Operations
public import Backport.Patch.Mathlib.SetTheory.Cardinal.Finite
public import Backport.Patch.Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Backport.Patch.Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Backport.Patch.Mathlib.Topology.Constructions
public import Backport.Patch.Mathlib.Topology.Constructions.SumProd
public import Backport.Patch.Mathlib.Topology.UniformSpace.Equiv
public import Backport.Patch.Mathlib.Topology.UnitInterval

/- Declarations of `Mathlib.Analysis.SpecialFunctions.Complex.Arg` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


/-!
# The argument of a complex number.

We define `arg : ℂ → ℝ`, returning a real number in the range $(-π, π]$,
such that for `x ≠ 0`, `sin (arg x) = x.im / x.abs` and `cos (arg x) = x.re / x.abs`,
while `arg 0` defaults to `0`
-/

@[expose] public section

open Filter Metric Set
open scoped ComplexConjugate Real Topology

namespace Complex
variable {a x z : ℂ}

-- TODO: Replace the next two lemmas by general facts about periodic functions

lemma arg_mul_eq_add_arg_sub_two_pi_iff {x y : ℂ} :
    (x * y).arg = x.arg + y.arg - 2 * π ↔ π < arg x + arg y := by
  by_cases! h : x = 0 ∨ y = 0
  · grind [arg_zero, arg_le_pi, Real.pi_pos]
  rw [← arg_coe_angle_toReal_eq_arg, arg_mul_coe_angle h.1 h.2, ← Real.Angle.coe_add,
    Real.Angle.toReal_coe_eq_self_sub_two_pi_iff]
  grind [arg_le_pi]



end Complex
