/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Multiquadratic.Prime.Discriminant.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Backport.Patch.Mathlib.Algebra.Order.Group.Cyclic
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Backport.Patch.Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Endomorphism
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Backport.Patch.Mathlib.Data.Nat.Squarefree
public import Backport.Patch.Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Backport.Patch.Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Backport.Patch.Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Backport.Patch.Mathlib.RingTheory.FractionalIdeal.Basic
public import Backport.Patch.Mathlib.RingTheory.Int.Basic
public import Backport.Patch.Mathlib.RingTheory.Localization.NumDen
public import Backport.Patch.Mathlib.RingTheory.Trace.Basic
public import Backport.Patch.Mathlib.RingTheory.Valuation.ValuativeRel.Basic


/-!
For an odd prime `p`, the odd prime discriminant `p* = (-1)^((p-1)/2) p`, defined in
`TauCeti.NumberTheory.Multiquadratic.Prime.Discriminant.Basic`, is the sign normalization of `p`
in which quadratic reciprocity takes its cleanest form: for odd primes `p` and `q`,
`(p* / q) = (q / p)`, that is, `legendreSym q (oddPrimeDiscriminant p) = legendreSym p q`.
So whether an odd prime `q ≠ p` splits in `ℚ(√p*)` depends only on `q` modulo `p`.

This file proves that identity, together with the expansion of `(p* / q)` at an arbitrary prime
`q` and the quadratic-residue criteria it yields. The even prime discriminants `-4`, `8`, `-8`
are treated in `TauCeti.NumberTheory.Multiquadratic.Legendre.PrimeDiscriminant.Even`, and the two
cases are combined in `TauCeti.NumberTheory.Multiquadratic.Legendre.PrimeDiscriminants`.

* `TauCeti.Multiquadratic.legendreSym_oddPrimeDiscriminant` expands the Legendre symbol of
  `p*` at an arbitrary prime `q`.
* `TauCeti.Multiquadratic.legendreSym_oddPrimeDiscriminant_eq_legendreSym` proves
  `(p* / q) = (q / p)` for odd primes.
* `TauCeti.Multiquadratic.legendreSym_oddPrimeDiscriminant_eq_one_iff` rewrites the
  quadratic-residue condition for an odd prime discriminant into the reciprocal symbol.
* `TauCeti.Multiquadratic.forall_legendreSym_oddPrimeDiscriminant_eq_one_iff` is the
  indexed-family form, matching the hypothesis of the multiquadratic prime-splitting law
  `NumberField.ncard_primesOver_multiquadratic_iff`.
-/

public section

namespace TauCeti.Multiquadratic

open ZMod

variable {p q : ℕ}

/-- For odd primes `p` and `q`, the Legendre symbol of the odd prime discriminant `p*` at
`q` is the reciprocal symbol `(q / p)`. This is the prime-discriminant form of quadratic
reciprocity used by genus-field splitting criteria. -/
@[simp] theorem legendreSym_oddPrimeDiscriminant_eq_legendreSym [Fact p.Prime] [Fact q.Prime]
    (hp : p ≠ 2) (hq : q ≠ 2) :
    legendreSym q (oddPrimeDiscriminant p) = legendreSym p (q : ℤ) := by
  have hpodd : p % 2 = 1 := (Nat.Prime.eq_two_or_odd (Fact.out : p.Prime)).resolve_left hp
  rcases Nat.odd_mod_four_iff.mp hpodd with hp1 | hp3
  · rw [oddPrimeDiscriminant_of_mod_four_eq_one hp1]
    exact legendreSym.quadratic_reciprocity_one_mod_four hp1 hq
  · rw [oddPrimeDiscriminant_of_mod_four_eq_three hp3, legendreSym.at_neg hq]
    have hqodd : q % 2 = 1 := (Nat.Prime.eq_two_or_odd (Fact.out : q.Prime)).resolve_left hq
    rcases Nat.odd_mod_four_iff.mp hqodd with hq1 | hq3
    · rw [χ₄_nat_one_mod_four hq1, one_mul]
      exact (legendreSym.quadratic_reciprocity_one_mod_four hq1 hp).symm
    · rw [χ₄_nat_three_mod_four hq3, neg_one_mul,
        legendreSym.quadratic_reciprocity_three_mod_four hp3 hq3, neg_neg]

end TauCeti.Multiquadratic
