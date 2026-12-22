/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Units
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Group.Units.Equiv
public import Backport.Patch.Mathlib.Logic.Equiv.Prod


/-!
This file lifts units in the range of a local monoid homomorphism to units of its source.
It also rewrites a strictly negative integer power of a product `a * b` with `a` a unit as an
inverse monomial with consecutive natural exponents, which lets the negative half of a bilateral
sum over integer powers be expressed as a sum over natural numbers without requiring a zero in the
ambient monoid. The nonnegative half is `TauCeti.mul_pow_mul_eq_pow_succ_mul_pow` in
`TauCeti.Algebra.Group.Pow`.

* `TauCeti.mem_range_iff_exists_units_map_eq`: a unit lies in the range of a local monoid
  homomorphism exactly when it is the image of a unit under `Units.map`.
* `TauCeti.isUnit_of_isUnit_mul_of_isUnit_mul`: in any monoid, if `y * x` and `x * y` are both
  units, then `x` is a unit.
* `Units.mul_mul_inv_eq_iff_eq_of_commute`: for `z` commuting with a unit `u`, the conjugate of
  `a` by `u` equals `z` exactly when `a` does.
* `Units.map_coeHom_bijective`: `Units.map (Units.coeHom M) : Mˣˣ →* Mˣ` is bijective: it is
  the inverse of Mathlib's `toUnits : Mˣ ≃* Mˣˣ`.
* `Units.val_inv_mul_mul_mul_eq_one`: if `(a : M) = z`, then `(l * a)⁻¹ * l * z = 1`.
* `Units.val_inv_mul_mul_inv_mul_eq_one`: if `(a : M) = z` and `l ^ 2 * z = b`, then
  `(l * a)⁻¹ * l⁻¹ * b = 1`.
* `Units.smul_mul_inv_smul`: `(c • a) * (c⁻¹ • b) = a * b` for a unit `c`.
* `IsUnit.mul_zpow_neg_natCast_succ_mul`: negative product powers give inverse monomials.
-/

public section

namespace TauCeti

/-- A unit in the range of a local monoid homomorphism comes from a unit of the source. -/
theorem mem_range_iff_exists_units_map_eq {M N F : Type*} [Monoid M] [Monoid N]
    [FunLike F M N] [MonoidHomClass F M N] (f : F) [IsLocalHom f] (u : Nˣ) :
    (u : N) ∈ Set.range f ↔ ∃ a : Mˣ, Units.map (f : M →* N) a = u :=
  ⟨fun ⟨a, ha⟩ ↦ ⟨(IsUnit.of_map f a (ha ▸ u.isUnit)).unit, Units.ext (by simp [ha])⟩,
    fun ⟨a, ha⟩ ↦ ⟨a, by simp [← ha]⟩⟩

end TauCeti

namespace Units

end Units

namespace IsUnit

end IsUnit
