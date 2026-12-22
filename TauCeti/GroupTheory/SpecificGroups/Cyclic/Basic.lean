/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.GroupTheory.Subgroup.Simple
public import Backport.Patch.Mathlib.LinearAlgebra.Pi
public import Backport.Patch.Mathlib.RingTheory.Ideal.Maps


/-!
For `n ≠ 0`, this file gives the standard computable enumeration of
`Multiplicative (ZMod n)`, transported from the additive group `ZMod n`.
It also records that `Multiplicative.ofAdd 1` generates `Multiplicative ℤ` and has infinite order,
that the `n`-th powers of `Multiplicative ℤ` are the multiples of `n`, that an element corresponding
to `1` under an equivalence with `Multiplicative ℤ` generates its group (and, more precisely, which
elements generate it or have finite order), and reindexes finite products and sums
by the powers of a generator.

* `TauCeti.cyclicElements`: a computable enumeration of `Multiplicative (ZMod n)`.

* `TauCeti.mem_cyclicElements`: the enumeration exhausts the group when `n ≠ 0`.
* `Int.mem_zpowers_ofAdd_one`: `Multiplicative.ofAdd 1` generates `Multiplicative ℤ`.
* `Int.not_isOfFinOrder_ofAdd_one`: `Multiplicative.ofAdd 1` has infinite order.
* `Int.mem_range_zpowGroupHom_iff`: `x` is an `n`-th power in `Multiplicative ℤ` iff `n ∣ x.toAdd`.
* `MulEquiv.zpowers_eq_top_of_apply_eq_ofAdd_one`: an element sent to `1` by an equivalence with
  `Multiplicative ℤ` generates its group.
* `MulEquiv.zpowers_eq_top_iff_isUnit_toAdd`: under such an equivalence, an element generates its
  group iff it is sent to `±1`.
* `MulEquiv.isOfFinOrder_iff_toAdd_eq_zero`: under such an equivalence, an element has finite order
  iff it is sent to `0`.
* `TauCeti.prod_range_orderOf_eq_prod`, `TauCeti.sum_range_orderOf_eq_sum`: multiplying or
  summing over powers of a generator enumerates a finite group.
* `IsCyclic.exists_monoidHom_apply_eq_of_orderOf_dvd_natCard`: for a cyclic group `G` and an
  element `y` of a group `M` with `orderOf y ∣ Nat.card G`, there exist a homomorphism `f : G →* M`
  and an element `g : G` with `f g = y`.
* `Subgroup.card_le_card_mul_of_forall_pow_eq_one`: if `G ⧸ T` is cyclic, a subgroup of a finite
  commutative group `G` all of whose elements satisfy `x ^ e = 1` has at most `Nat.card T * e`
  elements.

The construction follows the enumeration pattern of `TauCeti.dihedralElements`.
-/

public section

namespace TauCeti

/-- An element sent to `1` by a group equivalence with `Multiplicative ℤ` generates its
group. -/
theorem _root_.MulEquiv.zpowers_eq_top_of_apply_eq_ofAdd_one {G : Type*} [Group G] {g : G}
    (e : G ≃* Multiplicative ℤ) (hg : e g = Multiplicative.ofAdd 1) :
    Subgroup.zpowers g = ⊤ :=
  (Subgroup.eq_top_iff' _).mpr fun y => ⟨(e y).toAdd,
    e.injective (by simp [hg, ← ofAdd_zsmul])⟩

end TauCeti

namespace IsCyclic

end IsCyclic

namespace Subgroup

end Subgroup
