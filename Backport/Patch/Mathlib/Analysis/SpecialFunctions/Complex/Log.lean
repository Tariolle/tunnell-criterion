/-
Copyright (c) 2018 Chris Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Hughes, Abhimanyu Pallavi Sudhir, Jean Lo, Calle Sönne, Benjamin Davidson

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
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
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Complex.Arg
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

/- Declarations of `Mathlib.Analysis.SpecialFunctions.Complex.Log` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


/-!
# The complex `log` function

Basic properties, relationship with `exp`.
-/

@[expose] public section

noncomputable section

namespace Complex

open Set Filter Bornology

open scoped Real Topology ComplexConjugate

lemma log_mul_eq_add_log_sub_two_pi_mul_I_iff {x y : ℂ} :
    log (x * y) = log x + log y - 2 * π * I ↔ π < arg x + arg y := by
  rw [← arg_mul_eq_add_arg_sub_two_pi_iff]
  refine ⟨fun h ↦ by simpa [log_im] using congr(im $h), fun h ↦ ?_⟩
  have hx : x ≠ 0 := by grind [arg_le_pi, Real.pi_pos]
  have hy : y ≠ 0 := by grind [arg_le_pi, Real.pi_pos]
  simp [Complex.ext_iff, log_re, Real.log_mul, hx, hy, log_im, h]

alias ⟨_, log_mul_of_pi_lt⟩ := log_mul_eq_add_log_sub_two_pi_mul_I_iff

end Complex

section LogDeriv

open Complex Filter

open scoped Topology

variable {α : Type*}

variable [TopologicalSpace α]

end LogDeriv

namespace Complex

open Set
open scoped Real

end Complex
