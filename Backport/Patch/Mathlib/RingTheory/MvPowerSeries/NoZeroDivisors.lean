/-
Copyright (c) 2024 Antoine Chambert-Loir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antoine Chambert-Loir

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.MvPowerSeries.Order
import Mathlib.Data.Finsupp.WellFounded
import Mathlib.RingTheory.MvPowerSeries.LexOrder
public import Backport.Patch.Mathlib.Algebra.Algebra.Hom
public import Backport.Patch.Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Backport.Patch.Mathlib.Algebra.FreeMonoid.Basic
public import Backport.Patch.Mathlib.Algebra.Group.Prod
public import Backport.Patch.Mathlib.Algebra.MonoidAlgebra.Defs
public import Backport.Patch.Mathlib.Algebra.Order.Group.Action
public import Backport.Patch.Mathlib.Algebra.Ring.Equiv
public import Backport.Patch.Mathlib.Algebra.Ring.Parity
public import Backport.Patch.Mathlib.Algebra.Ring.Prod
public import Backport.Patch.Mathlib.Algebra.Ring.Subsemiring.Basic
public import Backport.Patch.Mathlib.Algebra.Ring.Subsemiring.Defs
public import Backport.Patch.Mathlib.Basic.Unique
public import Backport.Patch.Mathlib.Data.Subtype
public import Backport.Patch.Mathlib.Data.Sym.Sym2
public import Backport.Patch.Mathlib.LinearAlgebra.Pi
public import Backport.Patch.Mathlib.LinearAlgebra.Prod
public import Backport.Patch.Mathlib.Logic.Equiv.Prod
public import Backport.Patch.Mathlib.Logic.Equiv.Set
public import Backport.Patch.Mathlib.Order.Fin.Basic
public import Backport.Patch.Mathlib.Order.Hom.Basic
public import Backport.Patch.Mathlib.Order.RelIso.Basic
public import Backport.Patch.Mathlib.Order.Setoid.Basic

/- Declarations of `Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


/-! # ZeroDivisors in a MvPowerSeries ring

- `mem_nonZeroDivisors_of_constantCoeff` proves that
  a multivariate power series whose constant coefficient is not a zero divisor
  is itself not a zero divisor

- `MvPowerSeries.order_mul` : multiplicativity of `MvPowerSeries.order`
  if the semiring `R` has no zero divisors

## Instance

If `R` has `NoZeroDivisors`, then so does `MvPowerSeries σ R`.

## TODO

* Transfer/adapt these results to `HahnSeries`.

## Remark

The analogue of `Polynomial.notMem_nonZeroDivisors_iff`
(McCoy theorem) holds for power series over a Noetherian ring,
but not in general. See [Fields1971]
-/

public section

noncomputable section

open Finset (antidiagonal mem_antidiagonal)

namespace MvPowerSeries

open Finsupp nonZeroDivisors

variable {σ R : Type*}

section Semiring

variable [Semiring R]

-- TODO: derive from `mem_nonZeroDivisorsRight_of_constantCoeff` using `MulOpposite`

lemma monomial_mem_nonZeroDivisorsLeft {n : σ →₀ ℕ} {r} :
    monomial n r ∈ nonZeroDivisorsLeft (MvPowerSeries σ R) ↔ r ∈ nonZeroDivisorsLeft R := by
  constructor
  · intro H s hrs
    have := H (C s) (by rw [← monomial_zero_eq_C, monomial_mul_monomial]; ext; simp [hrs])
    simpa using congr(coeff 0 $this)
  · intro H p hrp
    ext i
    have := congr(coeff (i + n) $hrp)
    rw [coeff_monomial_mul, ite_eq_left le_add_self, add_tsub_cancel_right] at this
    simpa using H _ this

-- TODO: reduce duplication
lemma monomial_mem_nonZeroDivisorsRight {n : σ →₀ ℕ} {r} :
    monomial n r ∈ nonZeroDivisorsRight (MvPowerSeries σ R) ↔ r ∈ nonZeroDivisorsRight R := by
  constructor
  · intro H s hrs
    have := H (C s) (by rw [← monomial_zero_eq_C, monomial_mul_monomial]; ext; simp [hrs])
    simpa using congr(coeff 0 $this)
  · intro H p hrp
    ext i
    have := congr(coeff (i + n) $hrp)
    rw [coeff_mul_monomial, ite_eq_left le_add_self, add_tsub_cancel_right] at this
    simpa using H _ this

lemma monomial_mem_nonZeroDivisors {n : σ →₀ ℕ} {r} :
    monomial n r ∈ (MvPowerSeries σ R)⁰ ↔ r ∈ R⁰ :=
  monomial_mem_nonZeroDivisorsLeft.and monomial_mem_nonZeroDivisorsRight

lemma X_mem_nonZeroDivisors {i : σ} :
    X i ∈ (MvPowerSeries σ R)⁰ := by
  rw [X, monomial_mem_nonZeroDivisors]
  exact Submonoid.one_mem R⁰

end Semiring

variable [Semiring R] [NoZeroDivisors R]

end MvPowerSeries

end
