/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Finset.Defs
public import Backport.Patch.Mathlib.Algebra.Ring.Parity
public import Backport.Patch.Mathlib.Order.Hom.Basic


/-! # Nonnegative square roots of square elements

A square in a linearly ordered ring has a nonnegative square root, by taking the absolute
value of any square root. Only compatibility of the order with addition is needed.

Since squares in a linearly ordered ring are nonnegative, `-1` is not a square there
(`TauCeti.not_isSquare_neg_one`), and neither is the negative `-n` of a nonzero natural number
(`TauCeti.instFactNotIsSquareNegNatCast`, recorded as a `Fact` instance). For the same reason a
negated nonzero square `-c²` is never a nonzero square `d²`. So if the nonzero values `c k` have
pairwise distinct squares on the indices in a set `s` and on those outside it, then `k ↦ -c k²` on
`s` and `k ↦ c k²` off `s` is injective (`TauCeti.injective_ite_neg_sq`).
-/

public section

namespace TauCeti

/-- The negative `-n` of a nonzero natural number is not a square in a linearly ordered ring. -/
instance instFactNotIsSquareNegNatCast {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] (n : ℕ) [NeZero n] : Fact (¬ IsSquare (-(n : R))) :=
  ⟨not_isSquare_of_neg (neg_neg_of_pos (Nat.cast_pos.mpr (NeZero.pos n)))⟩

end TauCeti
