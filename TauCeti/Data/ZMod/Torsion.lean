/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import TauCeti.Data.ZMod.MulCastHom
public import Backport.Patch.Mathlib.Data.Sym.Sym2
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.GroupTheory.Subgroup.Simple
public import Backport.Patch.Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Pi
public import Backport.Patch.Mathlib.RingTheory.Ideal.Maps


/-!
For `N = m * k` with `m ≠ 0`, the elements of `ZMod N` killed by `m` are described by the
exactness at `ZMod N` of `ZMod m → ZMod N → ZMod k`, multiplication by `k` followed by reduction
(`ZMod.exact_mulCastHom_castHom` in `TauCeti.Data.ZMod.MulCastHom`). Such an element
is exactly the class of an integer multiple of `k`
(`ZMod.natCast_mul_eq_zero_iff_exists_eq_mul`). It is exactly one whose reduction modulo `k`
vanishes (`ZMod.natCast_mul_eq_zero_iff`). For `N ≠ 0`, it is exactly one whose representative is
divisible by `k` (`ZMod.dvd_val_iff_natCast_mul_eq_zero`).

Consequently, for nonzero `m` and `n`, the subgroup of `ZMod (m * n)` killed by `m` is additively
equivalent to `ZMod m`, by multiplication by `n` (`TauCeti.zmodTorsionByEquiv`). With `m = p` and
`n = p ^ k` this counts the elements killed by `p` in the prime-power cyclic factor
`ZMod (p * p ^ k)`, as required by the rank-two finite-abelian criterion. More generally, for
`d ≠ 0` exactly `gcd m d` elements of `ZMod d` are killed by `m` (`ZMod.card_torsionBy`): they are
the elements killed by `gcd m d`, a copy of `ZMod (gcd m d)`. Multiplied over the factors of a
product of cyclic groups, these counts determine its invariant factors.

In prime-power moduli, for every nonzero `p`, an element of `ZMod (p ^ (n + 1))` is killed by `p`
exactly when it is the reduction of a multiple of `p ^ n`
(`ZMod.zsmul_eq_zero_iff_exists_eq_pow_mul`). In the first nontrivial case, an element of
`ZMod (p ^ 2)` is killed by `p` exactly when it reduces to `0` modulo `p`
(`ZMod.cast_eq_zero_iff_natCast_mul_eq_zero`); this is what prevents a character of order `p`
from lifting modulo `p ^ 2`.
-/

public section

namespace ZMod

end ZMod

namespace TauCeti

/-- The homomorphism underlying `zmodTorsionByEquiv`: multiplication by `n`, `ZMod.mulCastHom`,
with codomain restricted to the `m`-torsion of `ZMod (m * n)`. -/
private def zmodTorsionByEquivHom (m n : ℕ) :
    ZMod m →+ AddSubgroup.torsionBy (ZMod (m * n)) (m : ℤ) :=
  (ZMod.mulCastHom n rfl).codRestrict _ fun x ↦ by
    rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      map_zero]

/-- An element of the `m`-torsion of `ZMod (m * n)` is killed by multiplication by `m`. -/
private theorem natCast_mul_coe_eq_zero {m n : ℕ}
    (y : AddSubgroup.torsionBy (ZMod (m * n)) (m : ℤ)) : (m : ZMod (m * n)) * y = 0 := by
  rw [← nsmul_eq_mul]
  exact AddSubgroup.torsionBy.nsmul y |> congrArg Subtype.val

/-- Multiplication by `n` is a bijection from `ZMod m` onto the `m`-torsion of `ZMod (m * n)`. -/
private theorem zmodTorsionByEquivHom_bijective (m n : ℕ) [NeZero m] [NeZero n] :
    Function.Bijective (zmodTorsionByEquivHom m n) := by
  refine ⟨fun a b hab ↦ ZMod.mulCastHom_injective n rfl (NeZero.ne n) (congrArg Subtype.val hab),
    fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := (ZMod.exact_mulCastHom_castHom n rfl y.val).1 <|
    (ZMod.natCast_mul_eq_zero_iff n rfl (NeZero.ne m) y.val).1 (natCast_mul_coe_eq_zero y)
  exact ⟨x, Subtype.ext hx⟩

/-- For nonzero `m` and `n`, the subgroup of `ZMod (m * n)` killed by `m` is additively
equivalent to `ZMod m`, by multiplication by `n`. -/
noncomputable def zmodTorsionByEquiv (m n : ℕ) [NeZero m] [NeZero n] :
    ZMod m ≃+ AddSubgroup.torsionBy (ZMod (m * n)) (m : ℤ) :=
  AddEquiv.ofBijective (zmodTorsionByEquivHom m n) (zmodTorsionByEquivHom_bijective m n)

end TauCeti

namespace ZMod

end ZMod

end
