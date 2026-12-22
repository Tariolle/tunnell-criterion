/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
public import Mathlib.Algebra.Regular.Basic
public import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.Defs
import Mathlib.Order.Filter.Cofinite
public import Backport.Patch.Mathlib.Algebra.Ring.Prod
public import Backport.Patch.Mathlib.GroupTheory.Index


/-!
This file provides the cast to a ground ring of Mathlib's unit-valued sign character
`Int.negOnePow : ℤ → ℤˣ`; the cast factors through `ℤ`.

* `TauCeti.negOnePowCast`: the scalar `(-1) ^ e` in a ground ring.

* `TauCeti.negOnePowCast_eq_of_even_sub`: exponents of the same parity give the same sign.
* `TauCeti.negOnePowCast_mul_finsum`: multiplication by a ground-ring sign commutes with `finsum`.
* `TauCeti.negOnePowCast_sum`: the sign of a finite sum is the product of the signs of its terms.
* `TauCeti.sum_range_negOnePowCast_telescope`: an alternating sum of products, in which one
  factor is replaced by a two-term correction, telescopes.
* `TauCeti.negOnePow_smul_eq_negOnePowCast_smul`: the unit-valued sign and its ground-ring cast
  induce the same scalar action on a module.
* `TauCeti.negOnePowCast_smul_mem`: the ground-ring signs preserve every additive subgroup.
* `TauCeti.map_negOnePowCast_smul`: additive homomorphisms commute with the ground-ring signs.
* `TauCeti.negOnePow_smul_eq_self_of_neg_one_eq_one`: the signs act trivially when `-1 = 1` in
  the ground ring.
* `Int.negOnePow_smul_negOnePow_smul`, `TauCeti.neg_one_pow_smul_neg_one_pow_smul`: the
  unit-valued sign and the power `(-1) ^ n` act as involutions.
* `TauCeti.neg_one_pow_smul_mem`: the power `(-1) ^ j` from the scalars preserves every additive
  subgroup.
* `TauCeti.neg_one_pow_mul_succ_div_two_succ`: the signs of successive triangular numbers, as
  natural-number powers of `-1`.
* `TauCeti.neg_one_pow_mul_succ_div_two_mul_neg_one_pow_mul_succ_div_two`: the signs of the
  triangular numbers of `a`, `b` and `a + 1 + b` combine to `(-1) ^ ((a + 1) (b + 1))`.
* `Int.negOnePow_mul_one_sub`, `Int.negOnePow_mul_two_sub`,
  `Int.negOnePow_mul_self_sub_mul_self`: signs of quadratic products.
* `Int.negOnePow_sub_sub_one`, `Int.negOnePow_eq_neg_of_odd_sub`,
  `Int.negOnePow_mul_negOnePow_sub`, `Int.negOnePow_add_one_sub`,
  `TauCeti.negOnePow_mul_negOnePow_of_even`: the parity identities behind the sign cancellations
  of twisted differentials.
* `TauCeti.negOnePow_smul_op_smul_negOnePow_smul_op_smul`: reassociating two right actions past
  two signs.
-/

public section

universe uR uA uI uM

namespace TauCeti

section NegOnePowCast

variable {R : Type uR} [Ring R]

section

variable {A : Type uA} [AddCommGroup A] [Module R A]

end

variable {A : Type uA}

end NegOnePowCast

section NegOnePowSMul

variable {A : Type uA} [AddGroup A]

/-- The sign `(-1) ^ e`, acting through the units of `ℤ`, acts as an involution. -/
@[simp]
theorem _root_.Int.negOnePow_smul_negOnePow_smul (e : ℤ) (a : A) :
    e.negOnePow • e.negOnePow • a = a := by
  rw [smul_smul, Int.units_mul_self, one_smul]

end NegOnePowSMul

section Parity

end Parity

section OppositeAction

variable {A : Type uA} {M : Type uM} [Monoid A] [AddCommGroup M] [DistribMulAction Aᵐᵒᵖ M]

end OppositeAction

section CommRing

variable {R : Type uR} [CommRing R]

end CommRing

end TauCeti
