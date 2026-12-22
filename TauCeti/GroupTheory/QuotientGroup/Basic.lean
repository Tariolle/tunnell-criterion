/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import TauCeti.Algebra.Group.Subgroup.Finite
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import Backport.Patch.Mathlib.GroupTheory.Index


/-!
A group `G` acts on the quotient `G ⧸ H` by translation.  This file records the stabilizer of a
coset for that action, and, for the trivial subgroup, the compatibility of the identification
`QuotientGroup.quotientBot : G ⧸ ⊥ ≃* G` with translation.

The stabilizer of the coset `sH` is the conjugate subgroup `sHs⁻¹`
(`TauCeti.stabilizer_quotientGroup_mk`); this is Mathlib's `MulAction.stabilizer_quotient`, which
covers the trivial coset, transported along `MulAction.stabilizer_smul_eq_stabilizer_map_conj`.
Read on elements, it says that `g` fixes `sH` exactly when `s⁻¹ g s` lies in `H`
(`TauCeti.smul_quotientGroup_mk_eq_self_iff`), which is the form a fixed-coset count is checked
in.  Reading that criterion over all of `G` counts the elements `x` with `x⁻¹ g x ∈ H`: they form
the preimage of the `g`-fixed cosets, a union of `|(G ⧸ H)^g|` cosets of `H`, hence there are
`|H| * |(G ⧸ H)^g|` of them (`Subgroup.natCard_mul_natCard_fixedBy`).

The cosets of `⊥` in a group `G` are the elements of `G`, and Mathlib's
`QuotientGroup.quotientBot` is that identification.  The identification is equivariant for left
translation, and the only element of `G` fixing a coset of `⊥` is the identity.

For a finite group, a sum can also be split over the left or right cosets of a subgroup by using
`Quotient.out` as a transversal.

* `TauCeti.stabilizer_quotientGroup_mk`: the stabilizer of `sH` in `G` is `sHs⁻¹`.
* `Subgroup.card_orbit_quotientGroup_mk`: the size of the `K`-orbit of `sH` is the relative
  index of `H` in the conjugate of `K` by `s⁻¹`.
* `Subgroup.card_orbit_quotientGroup_mk_eq_relIndex_inf`: the same size as the index of `K ⊓ sHs⁻¹`
  in `K`.
* `TauCeti.smul_quotientGroup_mk_eq_self_iff`: `g` fixes the coset `sH` exactly when `s⁻¹ g s`
  lies in `H`.
* `Subgroup.natCard_mul_natCard_fixedBy`: the elements conjugating `g` into `H` number
  `|H| * |(G ⧸ H)^g|`.
* `Subgroup.natCard_stabilizer_mul_natCard_mem_carrier`: counted by the conjugate they produce,
  the same elements number `|C_G(g)| * #(H ∩ [g])`.
* `Subgroup.natCard_fixedBy_mul_natCard`: the fixed-coset identity
  `#(G ⧸ H)^g · |H| = |C_G(g)| · #(H ∩ [g])`.
* `QuotientGroup.smul_eq_mk_mul`: for `N` normal, `G` acts on `G ⧸ N` by left multiplication
  through `G → G ⧸ N`.
* `TauCeti.smul_quotient_eq_self_of_mem`: an element of a normal subgroup fixes every coset.
* `TauCeti.quotientBot_equivariant`: `QuotientGroup.quotientBot` intertwines left translation on
  `G ⧸ ⊥` with left translation in `G`.
* `TauCeti.quotientBot_smul_eq_self_iff`: a group element fixes a coset of the trivial subgroup
  only when it is the identity.
* `Subgroup.sum_eq_sum_leftCosets` and `Subgroup.sum_eq_sum_rightCosets`: split a finite sum
  along the left or right cosets of a subgroup.
* `QuotientGroup.eq_subgroupOf`: two elements of a subgroup `H` lie in the same left coset of
  `N.subgroupOf H` exactly when they lie in the same left coset of `N`.
* `QuotientGroup.nontrivial_subgroupOf_of_inf_eq_bot`: `H ⧸ (Z ∩ H)` is nontrivial when `H`
  contains a nontrivial subgroup meeting `Z` trivially.
* `QuotientGroup.out_mul_out_mul_inv_mem`: the defect of the representatives chosen by
  `Quotient.out` from preserving multiplication lies in the subgroup.
* `QuotientGroup.op_out_inv_smul_injective`: distinct left cosets `t` of `H` give distinct right
  cosets `H t.out⁻¹`.
* `QuotientGroup.mk_list_prod`: the class of a list product is the product of the classes.
* `QuotientGroup.inv_mul_mul_list_prod_map_mul_mem`: central corrections can be absorbed into the
  two tail products of a word, modulo a normal subgroup.
* `QuotientGroup.mk_inv_eq_self_of_sq_mem`: the class of `s` is its own inverse when `s ^ 2`
  lies in the normal subgroup.
* `QuotientAddGroup.congr_mk`: the additive form of Mathlib's `QuotientGroup.congr_mk`.
* `QuotientGroup.image_mk_eq_univ_iff`: a set `K` meets every left coset of `Γ` exactly when
  `K * Γ = G`.
* `QuotientAddGroup.image_mk_eq_univ_iff`: the additive form, `K + Γ = G`.
* `QuotientGroup.mk'_bot_injective` and `QuotientAddGroup.mk'_bot_injective`: the quotient map by
  the trivial subgroup is injective.
-/

public section

open MulAction
open scoped Pointwise

-- Mathlib's `Subgroup.quotientEquivOfEq_mk` (a `rfl` lemma) is not a `simp` lemma. With it, `simp`
-- carries the class of a representative across an equality of subgroups.
attribute [simp] Subgroup.quotientEquivOfEq_mk

namespace TauCeti

variable {G : Type*} [Group G]

section Finite

attribute [local instance] Subgroup.fintypeOfFinite Subgroup.fintypeQuotientOfFiniteIndex

variable {M : Type*} [AddCommMonoid M] [Fintype G] (H : Subgroup G)

/-- Every element of a finite group `G` is uniquely the product of the `Quotient.out`
representative of a left coset of `H` and an element of `H`. -/
theorem _root_.Subgroup.sum_eq_sum_leftCosets (f : G → M) :
    ∑ g : G, f g = ∑ q : G ⧸ H, ∑ h : H, f (q.out * h) := by
  have hmk (q : G ⧸ H) (h : H) : ((q.out * h : G) : G ⧸ H) = q := by
    rw [QuotientGroup.mk_mul_of_mem _ h.property, QuotientGroup.out_eq']
  have hbij : Function.Bijective fun p : (G ⧸ H) × H => (p.1.out : G) * (p.2 : G) := by
    refine Function.bijective_iff_has_inverse.2 ⟨fun g => ((g : G ⧸ H),
      ⟨(Quotient.out (g : G ⧸ H))⁻¹ * g, QuotientGroup.eq.mp (QuotientGroup.out_eq' _)⟩),
      fun p => ?_, fun g => ?_⟩
    · refine Prod.ext (hmk p.1 p.2) (Subtype.ext ?_)
      simp [hmk p.1 p.2]
    · simp
  have key := Fintype.sum_bijective _ hbij
    (fun p : (G ⧸ H) × H => f ((p.1.out : G) * (p.2 : G))) f fun _ => rfl
  rw [← key, Fintype.sum_prod_type]

/-- The right-coset form of `Subgroup.sum_eq_sum_leftCosets`. -/
theorem _root_.Subgroup.sum_eq_sum_rightCosets (f : G → M) :
    ∑ g : G, f g = ∑ q : G ⧸ H, ∑ h : H, f ((h : G) * (q.out : G)⁻¹) := by
  have h1 : ∑ g : G, f g = ∑ g : G, f g⁻¹ :=
    Fintype.sum_equiv (Equiv.inv G) _ _ fun _ => by simp
  rw [h1, H.sum_eq_sum_leftCosets fun g => f g⁻¹]
  refine Finset.sum_congr rfl fun q _ => ?_
  exact (Fintype.sum_equiv (Equiv.inv H) (fun h => f ((h : G) * (q.out : G)⁻¹))
    (fun h => f ((q.out * (h : G))⁻¹)) fun _ => by simp).symm

end Finite

/-- `QuotientAddGroup.congr` sends the class of an element to the class of its image. This is the
additive form of `QuotientGroup.congr_mk`, which Mathlib states only for groups. -/
@[simp]
theorem _root_.QuotientAddGroup.congr_mk {G H : Type*} [AddGroup G] [AddGroup H]
    (G' : AddSubgroup G) (H' : AddSubgroup H) [G'.Normal] [H'.Normal] (e : G ≃+ H)
    (he : G'.map (e : G →+ H) = H') (x : G) :
    QuotientAddGroup.congr G' H' e he (x : G ⧸ G') = (e x : H ⧸ H') :=
  rfl

attribute [to_additive existing] QuotientGroup.congr_mk

end TauCeti

namespace QuotientGroup

open Set

variable {G : Type*} [Group G] {Γ : Subgroup G}

end QuotientGroup
