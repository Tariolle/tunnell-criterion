/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Parity
public import Backport.Patch.Mathlib.Algebra.Ring.Parity


/-!
This file records the identity `1 - (-x)^{2n+1} = 1 + x^{2n+1}` in a ring, which turns a product
of factors `1 - (-q)^{2n+1}` into a product of factors `1 + q^{2n+1}`, and three sign cancellations
for powers of `-1` in a monoid with a distributive negation: an even summand of the exponent can be
dropped, two equal powers of `-1` cancel (also against a further factor), and
`(-1)^{m + i} (-1)^m = (-1)^i`. It also records that a power of `-1` moves to the front of a
product, and that multiplying a sign `±1` by a power of `-1` gives a sign.

Finally, it records that a nonzero even element keeps `2` nonzero: `Even.two_ne_zero_of_ne_zero`.
Combined with `Even.intCast`, a hypothesis `(n : R) ≠ 0` on an even integer `n` yields
`(2 : R) ≠ 0`.
-/

public section

namespace TauCeti

section NegOnePow

variable {α : Type*} [Monoid α] [HasDistribNeg α]

end NegOnePow

end TauCeti

/-- **A nonzero even element forces `2` to be nonzero**: it is `2` times something, so a vanishing
`2` would make it vanish too. -/
theorem Even.two_ne_zero_of_ne_zero {R : Type*} [NonAssocSemiring R] {x : R} (hx : Even x)
    (h : x ≠ 0) : (2 : R) ≠ 0 := by
  obtain ⟨y, rfl⟩ := hx
  exact fun h₂ ↦ h (by rw [← two_mul, h₂, zero_mul])

end
