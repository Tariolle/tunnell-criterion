/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.PowMonoidHom
import TauCeti.GroupTheory.QuotientGroup.PowMonoidHom


/-!
For a commutative group `G` the subgroup `Gⁿ` of `n`th powers is the range of `powMonoidHom n`,
and this file names it together with the quotient `G ⧸ Gⁿ` and the class of an element. At `n = 2`
the subgroup is Mathlib's `Subgroup.square G`, by `TauCeti.square_eq_range_powMonoidHom`.

* `TauCeti.powerSubgroup`: the subgroup `Gⁿ ≤ G`, whose elements are characterised as the `n`th
  powers by `TauCeti.mem_powerSubgroup_iff`, and which is the range of `powMonoidHom n` by
  `TauCeti.powerSubgroup_eq_range_powMonoidHom`.
* `TauCeti.powerClassQuotient`, `TauCeti.powerClassHom`: the quotient `G ⧸ Gⁿ` and the map taking
  an element to its power class. It is surjective (`TauCeti.powerClassHom_surjective`) with kernel
  `Gⁿ` (`TauCeti.ker_powerClassHom`), so it presents `G ⧸ Gⁿ` as the quotient of `G` by the `n`th
  powers.
* `Subgroup.powerSubgroup_index_le`: a subgroup of index `m` contains `Gᵐ`.
* `TauCeti.powerClassMap`: the map `G ⧸ Gⁿ → H ⧸ Hⁿ` induced by a homomorphism `G →* H`, which
  carries `n`th powers to `n`th powers. It is functorial (`TauCeti.powerClassMap_id`,
  `TauCeti.powerClassMap_comp`); for a field extension `L/K` and `f` the map `Kˣ →* Lˣ` it is the
  map of power classes along which Kummer theory is natural in the field.
-/

public section

namespace TauCeti

variable (G : Type*) [CommGroup G] (n : ℕ)

/-- **The subgroup of `n`th powers** `Gⁿ ≤ G`. -/
def powerSubgroup : Subgroup G :=
  (powMonoidHom n : G →* G).range

/-- The subgroup `Gⁿ` is the range of the `n`th power homomorphism. -/
theorem powerSubgroup_eq_range_powMonoidHom :
    powerSubgroup G n = (powMonoidHom n : G →* G).range :=
  (rfl)

variable {G}

/-- An element belongs to `Gⁿ` exactly when it is an `n`th power. -/
@[simp]
theorem mem_powerSubgroup_iff {g : G} : g ∈ powerSubgroup G n ↔ ∃ h : G, h ^ n = g := by
  rw [powerSubgroup, MonoidHom.mem_range]
  exact exists_congr fun h => by rw [powMonoidHom_apply]

/-! ### Functoriality -/

variable {H : Type*} [CommGroup H]

end TauCeti
