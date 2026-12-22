/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.Group.Equiv.TypeTags
public import TauCeti.Algebra.Group.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Defs
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.PNat.Basic
import TauCeti.Data.ZMod.Count
public import Backport.Patch.Mathlib.Algebra.Order.Group.Cyclic
public import Backport.Patch.Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Endomorphism
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Backport.Patch.Mathlib.Data.Nat.Squarefree
public import Backport.Patch.Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Backport.Patch.Mathlib.RingTheory.FractionalIdeal.Basic
public import Backport.Patch.Mathlib.RingTheory.Int.Basic
public import Backport.Patch.Mathlib.RingTheory.Localization.NumDen
public import Backport.Patch.Mathlib.RingTheory.Trace.Basic
public import Backport.Patch.Mathlib.RingTheory.Valuation.ValuativeRel.Basic
public import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
Mathlib's `ZMod.toCircle` sends `j : ZMod N` to `exp (2πij/N)`. At level `2n` it sends `n`
to `exp (πi) = -1`, giving conversions between products of `{±1}`-signs and `ZMod (2 * n)`
half-level shifts under `ZMod.stdAddChar`. The distance from `1` to a character value is bounded
below using the distance of the corresponding residue to zero around the circle. The resulting
reciprocal-chord and geometric-sum bounds give `N` times the harmonic number `H_{N-1}`, and hence a
logarithmic estimate, after summing over nonzero frequencies.

* `ZMod.coe_toCircle_natCast_self`: `ZMod.toCircle (n : ZMod (2n)) = -1`.
* `ZMod.stdAddChar_natCast_self`: `ZMod.stdAddChar (n : ZMod (2n)) = -1`.
* `ZMod.prod_pow_mul_stdAddChar_eq_stdAddChar_add_ite`: absorbing a product of `{±1}` powers into
  a `ZMod (2n)` shift inside `stdAddChar`.
* `ZMod.stdAddChar_sum_add_ite_eq_prod_pow_mul_stdAddChar`: expanding a sum of conditional `n`
  shifts inside `stdAddChar` into a product of `{±1}` powers.
* `ZMod.le_norm_stdAddChar_sub_one`: a lower bound for the distance to `1`.
* `ZMod.map_stdAddChar_of_map_stdAddChar_one`: a multiplicative map of `ℂ` sending `ζ_N` to
  `ζ_N^d` sends every character value `stdAddChar j` to `stdAddChar (d * j)`.
* `ZMod.isPrimitiveRoot_stdAddChar_one`: `ζ_N = stdAddChar 1` is a primitive `N`-th root of unity.
* `ZMod.exists_map_stdAddChar_one_eq`: every ring endomorphism of `ℂ` sends `ζ_N` to `ζ_N^d` for
  a unit `d` of `ZMod N`.
* `ZMod.stdAddChar_intCast_natCast_mul`: for `N = m n`, the standard character modulo `N` at
  `n x` is the standard character modulo `m` at `x`.
* `ZMod.stdAddChar_intCast_eq_mul_of_add_eq_one`: if `u n + v m = 1`, then
  `e(k / (m n)) = e(u k / m) e(v k / n)` for every integer `k`.
* `ZMod.stdAddChar_eq_mul_of_coprime`: for coprime `c₁, c₂`, the standard character modulo
  `c₁ c₂` is `e(c₂' x / c₁) e(c₁' x / c₂)` with `c₂' c₂ ≡ 1 (mod c₁)` and `c₁' c₁ ≡ 1 (mod c₂)`.
* `ZMod.stdAddChar_compAddMonoidHom_chineseRemainder_symm`: the same statement for characters,
  along the inverse of `ZMod.chineseRemainder` and with `AddChar.coprodEquiv`.
* `ZMod.two_div_norm_stdAddChar_sub_one_le`: an upper bound for the reciprocal chord length.
* `ZMod.norm_sum_range_stdAddChar_mul_add_le`: a geometric-sum bound at nonzero frequency.
* `ZMod.sum_norm_sum_range_stdAddChar_mul_add_le_harmonic`: the summed geometric-sum bound,
  in terms of the harmonic number `H_{N-1}`.
* `ZMod.sum_norm_sum_range_stdAddChar_mul_add_le`: the summed geometric-sum bound, in terms of
  the logarithm of the modulus.
-/

public section

namespace ZMod

open Finset
open scoped Real

variable {N : ℕ} [NeZero N]

/-- **The standard additive character at a multiple.** For `N = m n`, the standard additive
character modulo `N` at `n x` is the standard additive character modulo `m` at `x`: both are
`e^(2π i x / m)`. -/
theorem stdAddChar_intCast_natCast_mul {N m n : ℕ} [NeZero N] [NeZero m] (hN : N = m * n)
    (x : ℤ) : stdAddChar (((n * x : ℤ) : ZMod N)) = stdAddChar (x : ZMod m) := by
  subst hN
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (right_ne_zero_of_mul (NeZero.ne (m * n)))
  rw [stdAddChar_coe, stdAddChar_coe]
  congr 1
  push_cast
  field_simp

/-- **The standard character at an integer, for coprime moduli.** If `u n + v m = 1`, then
`e(k / (m n)) = e(u k / m) e(v k / n)`, where `e(t) = exp (2πi t)`. In the Gauss sum of an
integer quadratic form modulo coprime `m` and `n`, this identity splits the character at the
value `k` of the quadratic form into one factor modulo each of `m` and `n`. -/
theorem stdAddChar_intCast_eq_mul_of_add_eq_one {m n : ℕ} [NeZero m] [NeZero n] {u v : ℤ}
    (huv : u * n + v * m = 1) (k : ℤ) :
    stdAddChar (k : ZMod (m * n)) =
      stdAddChar ((u * k : ℤ) : ZMod m) * stdAddChar ((v * k : ℤ) : ZMod n) := by
  -- The computation is adapted from the coprime case of the quadratic Gauss sum,
  -- `Matrix.sum_stdAddChar_dotProduct_mulVec_mul`.
  have hk : k = n * (u * k) + m * (v * k) := by linear_combination (-k) * huv
  conv_lhs => rw [hk]
  rw [Int.cast_add, AddChar.map_add_eq_mul, stdAddChar_intCast_natCast_mul rfl,
    stdAddChar_intCast_natCast_mul (mul_comm m n)]

end ZMod
