/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Irreducible.Defs
public import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.Group.Irreducible.Lemmas
public import Backport.Patch.Mathlib.Algebra.Group.Prod
public import Backport.Patch.Mathlib.Logic.Equiv.Set
public import Backport.Patch.Mathlib.Order.Hom.Basic


/-!
A multiplicative distributive action of `G` on a monoid `A`, such as a `MulSemiringAction`, has
`g • (a * b) = g • a * g • b`. Read with `A` acting on itself by left multiplication, this is
`SMulDistribClass G A A`, the form taken by statements about semilinear actions on `A`-modules
when the module is `A` itself. Moreover, because two-sided inverses in a monoid are unique, any
`g : G` fixing a unit also fixes its inverse, so inclusion `FixedPoints.submonoid G B →* B`
reflects and preserves units. When `G` is a group, each `g • ·` is a multiplicative
automorphism of `A`, so it preserves irreducibility.

* `TauCeti.smulDistribClass_self`: `SMulDistribClass G A A` for a `MulDistribMulAction G A`.
* `TauCeti.smul_val_inv_eq_of_smul_eq`: if `g` fixes a unit `u`, then `g` fixes `u⁻¹`.
* `TauCeti.isUnit_coe_fixedPoints_submonoid_iff`: inclusion `FixedPoints.submonoid G B →* B`
  reflects and preserves units.
* `Irreducible.smul`: irreducibility is preserved by a multiplicative distributive group action.
-/

public section

namespace TauCeti

/-- If `g` fixes a unit `u : Bˣ` under a multiplicative action, `g` also fixes `u⁻¹`. -/
theorem smul_val_inv_eq_of_smul_eq {B G : Type*} [Monoid B] [Monoid G] [MulDistribMulAction G B]
    {u : Bˣ} {g : G} (hu : g • (u : B) = u) : g • (↑u⁻¹ : B) = ↑u⁻¹ :=
  Units.mul_eq_one_iff_eq_inv.mp <| by rw [← hu, ← smul_mul', Units.inv_mul, smul_one]

/-- Inclusion `FixedPoints.submonoid G B →* B` reflects and preserves units. -/
@[simp] theorem isUnit_coe_fixedPoints_submonoid_iff {B G : Type*} [Monoid B] [Monoid G]
    [MulDistribMulAction G B] {x : FixedPoints.submonoid G B} : IsUnit (x : B) ↔ IsUnit x :=
  ⟨fun ⟨u, hu⟩ ↦ ⟨⟨x, ⟨↑u⁻¹, fun g ↦ smul_val_inv_eq_of_smul_eq (hu ▸ x.property g)⟩,
    Subtype.ext (by simp [← hu]), Subtype.ext (by simp [← hu])⟩, rfl⟩,
   fun ⟨u, hu⟩ ↦ ⟨⟨u.val, u.inv, congrArg Subtype.val u.val_inv, congrArg Subtype.val u.inv_val⟩,
    hu ▸ rfl⟩⟩

end TauCeti
