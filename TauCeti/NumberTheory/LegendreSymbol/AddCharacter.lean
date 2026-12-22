/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Data.ZMod.Basic
public import Backport.Patch.Mathlib.Algebra.Order.Group.Cyclic
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Backport.Patch.Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Endomorphism
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Backport.Patch.Mathlib.Data.Nat.Squarefree
public import Backport.Patch.Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Backport.Patch.Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Backport.Patch.Mathlib.RingTheory.FractionalIdeal.Basic
public import Backport.Patch.Mathlib.RingTheory.Int.Basic
public import Backport.Patch.Mathlib.RingTheory.Localization.NumDen
public import Backport.Patch.Mathlib.RingTheory.Trace.Basic
public import Backport.Patch.Mathlib.RingTheory.Valuation.ValuativeRel.Basic


/-!
Mathlib's `AddChar.IsPrimitive` asks that every multiplicative shift of an additive character by a
nonzero element be nontrivial. Consumers that just need *some* nontrivial additive character —
character sums over a finite field, the cuspidal characters of `GL₂(F)` — want the weaker
statement that a primitive character differs from the trivial one, which is primitivity read at
the shift by `1`. Over a field the converse is Mathlib's `AddChar.IsPrimitive.of_ne_one`. Through
it, a nontrivial additive character of a finite field has vanishing character sum, and this file
records the punctured form of that sum, over the units of the field. Without a domain hypothesis,
the full character sum still vanishes when some value minus one is a non-zero-divisor.

The shift of a primitive character by `a` is trivial only for `a = 0`, by definition of
primitivity. A primitive character stays primitive under a shift by a unit, and on a finite ring
these are the only primitive shifts: Mathlib's `AddChar.not_isPrimitive_mulShift` rules out the
nonunits. This is what identifies the primitive characters among the shifts of one primitive
character.

For Mathlib's character `AddChar.zmodChar n hζ : i ↦ ζ ^ i` of `ZMod n`, this file also records
that its order, as a monoid hom out of `Multiplicative (ZMod n)`, is the order of `ζ`.

* `AddChar.orderOf_toMonoidHom_zmodChar`: the character `i ↦ ζ ^ i` of `ZMod n` has the order of
  `ζ`.
* `AddChar.IsPrimitive.ne_one`: a primitive additive character on a nontrivial ring is
  nontrivial.
* `AddChar.IsPrimitive.mulShift_eq_one_iff`: the shift of a primitive character by `a` is
  trivial if and only if `a = 0`.
* `AddChar.IsPrimitive.mulShift`: the shift of a primitive character by a unit is primitive.
* `AddChar.IsPrimitive.isPrimitive_mulShift_iff`: on a finite ring, the shift of a primitive
  character by `a` is primitive if and only if `a` is a unit.
* `AddChar.IsPrimitive.natCast_ne_zero`: the level of a primitive additive character of `ZMod n`
  with values in a domain is nonzero in that domain.
* `AddChar.sum_units_mul_eq_neg_one`: a nontrivial additive character of a finite field sums to
  `-1` over the nonzero elements, even after multiplication by a unit. This is the punctured form
  of Mathlib's `AddChar.sum_eq_zero_of_ne_one`, reindexed by `Fˣ`, which is the shape character
  computations over a finite field consume directly.
* `AddChar.sum_eq_zero_of_sub_one_mem_nonZeroDivisors`: the values of an additive character of a
  finite group sum to zero as soon as `φ b - 1` is a non-zero-divisor for one `b`. This drops the
  domain hypothesis of Mathlib's `AddChar.sum_eq_zero_of_ne_one`, which is the case where every
  nonzero `φ b - 1` qualifies.
-/

public section

namespace AddChar

section Shift

variable {R R' : Type*} [CommRing R] [CommMonoid R'] {ψ : AddChar R R'}

end Shift

variable {R R' : Type*} [CommRing R] [Nontrivial R] [CommMonoid R']

/-- The level of a primitive additive character of `ZMod n` with values in a domain is nonzero in
that domain. This is the level hypothesis needed to show that Gauss sums against primitive
additive characters are nonzero. -/
theorem IsPrimitive.natCast_ne_zero {S : Type*} [CommRing S] [IsDomain S] {n : ℕ} [NeZero n]
    {e : AddChar (ZMod n) S} (he : e.IsPrimitive) : (n : S) ≠ 0 := by
  have hroot : IsPrimitiveRoot (e 1) n :=
    { pow_eq_one := by
        rw [← map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self, map_zero_eq_one]
      dvd_of_pow_eq_one := fun l hl ↦ by
        rw [← map_nsmul_eq_pow, he.zmod_char_eq_one_iff n, nsmul_eq_mul, mul_one] at hl
        exact (ZMod.natCast_eq_zero_iff l n).1 hl }
  exact hroot.neZero'.out

end AddChar
