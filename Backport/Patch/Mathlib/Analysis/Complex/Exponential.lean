/-
Copyright (c) 2018 Chris Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Hughes, Abhimanyu Pallavi Sudhir

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.Order.CauSeq.BigOperators
public import Mathlib.Algebra.Order.Star.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Tactic.NormNum.BigOperators
public import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Algebra.CharP.Defs
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Data.Nat.Choose.Sum
public import Backport.Patch.Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Backport.Patch.Mathlib.Algebra.FreeMonoid.Basic
public import Backport.Patch.Mathlib.Algebra.Group.Prod
public import Backport.Patch.Mathlib.Algebra.Order.Hom.MonoidWithZero
public import Backport.Patch.Mathlib.Algebra.Ring.Equiv
public import Backport.Patch.Mathlib.Algebra.Ring.GeomSum
public import Backport.Patch.Mathlib.Algebra.Ring.Parity
public import Backport.Patch.Mathlib.Algebra.Ring.Prod
public import Backport.Patch.Mathlib.Algebra.Ring.Subsemiring.Basic
public import Backport.Patch.Mathlib.Algebra.Ring.Subsemiring.Defs
public import Backport.Patch.Mathlib.Basic.Unique
public import Backport.Patch.Mathlib.Data.EReal.Basic
public import Backport.Patch.Mathlib.Data.Subtype
public import Backport.Patch.Mathlib.Logic.Equiv.Prod
public import Backport.Patch.Mathlib.Logic.Equiv.Set
public import Backport.Patch.Mathlib.Order.Fin.Basic
public import Backport.Patch.Mathlib.Order.Hom.Basic
public import Backport.Patch.Mathlib.Order.RelIso.Basic
public import Backport.Patch.Mathlib.Order.Setoid.Basic
public import Backport.Patch.Mathlib.SetTheory.Cardinal.Finite
public import Backport.Patch.Mathlib.Topology.Constructions
public import Backport.Patch.Mathlib.Topology.Constructions.SumProd

/- Declarations of `Mathlib.Analysis.Complex.Exponential` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


/-!
# Exponential Function

This file contains the definitions of the real and complex exponential function.

## Main definitions

* `Complex.exp`: The complex exponential function, defined via its Taylor series

* `Real.exp`: The real exponential function, defined as the real part of the complex exponential
-/

@[expose] public section

open CauSeq Finset IsAbsoluteValue
open scoped ComplexConjugate

namespace Complex

noncomputable section

end

end Complex

namespace Real

open Complex

noncomputable section

end

end Real

namespace Complex

variable (x y : ℂ)

lemma exp_mul_natCast (x : ℂ) (n : ℕ) : exp (x * n) = exp x ^ n := by
  rw [← nsmul_eq_mul', exp_nsmul]

lemma exp_natCast_mul (n : ℕ) (x : ℂ) : exp (n * x) = exp x ^ n := by
  rw [mul_comm, exp_mul_natCast]

lemma exp_mul_intCast (x : ℂ) : ∀ n : ℤ, exp (x * n) = exp x ^ n
  | (n : ℕ) => by simp [exp_mul_natCast]
  | .negSucc n => by rw [Int.cast_negSucc, zpow_negSucc, mul_neg, exp_neg, exp_mul_natCast]

lemma exp_intCast_mul (n : ℤ) (x : ℂ) : exp (n * x) = exp x ^ n := by
  rw [mul_comm, exp_mul_intCast]

end Complex

namespace Real

open Complex

variable (x y : ℝ)

nonrec lemma exp_mul_natCast (x : ℝ) (n : ℕ) : exp (x * n) = exp x ^ n :=
  ofReal_injective (by simp [exp_mul_natCast])

lemma exp_natCast_mul (n : ℕ) (x : ℝ) : exp (n * x) = exp x ^ n := by
  rw [mul_comm, exp_mul_natCast]

open IsAbsoluteValue Nat

end Real

namespace Complex

end Complex

namespace Real

open Complex Finset

end Real

namespace Mathlib.Meta.Positivity
open Lean.Meta Qq

end Mathlib.Meta.Positivity

namespace Complex

end Complex
