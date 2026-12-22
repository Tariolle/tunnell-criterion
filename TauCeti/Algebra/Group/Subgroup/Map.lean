/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Tactic.Group
public import Backport.Patch.Mathlib.Algebra.Group.Prod
public import Backport.Patch.Mathlib.Algebra.Ring.Parity
public import Backport.Patch.Mathlib.Order.Setoid.Basic


/-!
Lemmas on how homomorphisms act on subgroups: the centre and kernels of surjections, the
derived subgroup transported along isomorphisms, conjugation and images of subgroups, coset
spaces and quotient maps, subgroup closure, and the action of a subgroup through a scalar
action of `G`.

An isomorphism carrying a subgroup `A` onto a subgroup `B` restricts to an isomorphism `↥A ≃* ↥B`,
and carries the coset space `G ⧸ A` bijectively onto `H ⧸ B`.
That restriction is `TauCeti.Subgroup.congrOfMapEq`, and every subgroup a construction transports
along an isomorphism — here the derived subgroup, elsewhere the fixed subgroup of an endomorphism —
uses it rather than repeating the composition of `MulEquiv.subgroupMap` with
`MulEquiv.subgroupCongr`.

* `TauCeti.Subgroup.congrOfMapEq`: the isomorphism of subgroups restricted from an isomorphism of
  groups carrying the one onto the other.
* `MulEquiv.commutatorCongr`: its instance for the derived subgroup.
* `MonoidHom.subgroupCongr`: a homomorphism of subgroups transported along equalities of its
  domain and codomain, for reading a construction through two presentations of the subgroups it
  connects.
* `TauCeti.QuotientGroup.congrOfMapEq`: its coset-space companion — an isomorphism carrying `A`
  onto `B` gives a bijection `G ⧸ A ≃ H ⧸ B`. Neither subgroup need be normal, which is what
  distinguishes it from Mathlib's `QuotientGroup.congr`.
* `TauCeti.QuotientGroup.mapComap`: the coset-space map `G ⧸ ψ⁻¹(B) → H ⧸ B`, `[g] ↦ [ψ g]`,
  along a homomorphism `ψ : G →* H`; neither subgroup need be normal.
* `TauCeti.QuotientGroup.congrComapOfSurjectiveMk`: a homomorphism `ψ : G →* H` meeting every
  coset of `B` gives a bijection `G ⧸ ψ⁻¹(B) ≃ H ⧸ B`, namely `mapComap`.
* `TauCeti.QuotientGroup.congrOfSurjectiveOfKerLe`: coset spaces transport along a surjection
  whose kernel lies in the subgroup.
* `MonoidHom.subgroupOrderEmbedding`: the order embedding of subgroup lattices induced by an
  injective group homomorphism.

* `MonoidHom.center_le_ker`: the centre lies in the kernel of a surjection onto a
  centreless group.
* `Subgroup.map_inf_comap`, `AddSubgroup.map_inf_comap`: the image of `H ⊓ f⁻¹(K)` is
  `f(H) ⊓ K`.
* `Subgroup.normalCore_comap_of_forall_exists_mul_eq`: the normal core of `f⁻¹(B)` is the preimage
  of the normal core of `B` when every element is `f x * b` with `b` in the normalizer of `B`.
* `Subgroup.normalCore_inf_eq_bot_of_disjoint_map_conj`,
  `AddSubgroup.normalCore_inf_eq_bot_of_disjoint_map_addConj`: if `U` is disjoint from a
  `w`-conjugate of `B`, then the normal core of `B` meets `U` trivially.
* `Subgroup.mul_mul_injective_of_disjoint`: the coordinates `u n b` are unique when `U`
  meets `n B n⁻¹` trivially.
* `Subgroup.map_conj_map_conj`: successive conjugations of a subgroup compose to one
  conjugation.
* `Subgroup.le_map_conj_of_forall_coe_eq`: `V` lies in `gUg⁻¹` when a map `V → U` sends each `v`
  to `g⁻¹ v g`.
* `Subgroup.map_map_conj`: the image of a conjugate subgroup is the conjugate of the image.
* `Subgroup.comap_map_conj`: the preimage of a conjugate subgroup is the conjugate of the
  preimage.
* `Subgroup.normal_subgroupOf_map_range`, `AddSubgroup.normal_addSubgroupOf_map_range`: the image
  of a normal subgroup is normal in the range of the homomorphism.
* `Subgroup.map_quotientGroupMap_map_mk'`: taking images in quotients commutes with the maps
  induced on quotients.
* `QuotientGroup.map_mk'_eq_top`, `QuotientAddGroup.map_mk'_eq_top`: the image of `K` in `G ⧸ N`
  is everything exactly when `N ⊔ K = ⊤`.
* `TauCeti.QuotientGroup.injective_mapComap`, `TauCeti.QuotientGroup.surjective_mapComap_iff`:
  the coset-space map is injective, and surjective exactly when `ψ` meets every coset of `B`.
* `MonoidHom.subgroupCongr_injective`: transport along equalities of the domain and codomain
  preserves injectivity.
* `Subgroup.subtype_comp_subgroupOfEquivOfLe`, `TauCeti.Subgroup.subtype_comp_congrOfMapEq`: the
  isomorphisms `subgroupOfEquivOfLe` and `congrOfMapEq` commute with the inclusions of subgroups.
* `Subgroup.subgroupOf_smul_eq`: the actions of `V` and of `V.subgroupOf U` through a scalar
  action of `G` agree on elements with the same image in `G`.
* `MonoidHom.closure_preimage_eq_of_injective`, `AddMonoidHom.closure_preimage_eq_of_injective`:
  taking subgroup closure commutes with preimage under an injective homomorphism when the
  generating set lies in its range.
* `MonoidHom.map_eq_of_map_le_of_map_le_map_pow` and
  `AddMonoidHom.map_eq_of_map_le_of_map_le_map_nsmul`: homomorphisms inverse up to `n` identify
  subgroup images when the target subgroup has no nontrivial `n`-torsion.
-/

public section

namespace TauCeti

variable {G H : Type*} [Group G] [Group H]


/-- An injective group homomorphism embeds the subgroup lattice of its domain into that of its
codomain by taking images. -/
def _root_.MonoidHom.subgroupOrderEmbedding (f : G →* H) (hf : Function.Injective f) :
    Subgroup G ↪o Subgroup H :=
  OrderEmbedding.ofMapLEIff (Subgroup.map f)
    (fun _ _ ↦ Subgroup.map_le_map_iff_of_injective hf)

/-- The subgroup order embedding induced by an injective homomorphism takes subgroup images. -/
@[simp]
theorem _root_.MonoidHom.subgroupOrderEmbedding_apply (f : G →* H)
    (hf : Function.Injective f) (K : Subgroup G) :
    f.subgroupOrderEmbedding hf K = K.map f := by
  rfl

/-- The actions of a subgroup `V` of `G` and of the subgroup `V.subgroupOf U` of `U` (the preimage
of `V` in `U`) on a type with a scalar action of `G` agree on elements with the same image in `G`:
both are restrictions of the action of `G`. When `V ≤ U`, so that `V.subgroupOf U` is a copy of
`V`, this is the compatibility of actions under which `TauCeti.DiscreteCoind.transIso` identifies
`Coind_U^G (Coind_{V ⊓ U}^U M)` with `Coind_V^G M`. The lemma itself holds for all `U` and `V`. -/
theorem _root_.Subgroup.subgroupOf_smul_eq (U V : Subgroup G)
    (M : Type*) [SMul G M] (v : V.subgroupOf U) (w : V) (a : M)
    (h : ((v : U) : G) = (w : G)) : w • a = v • a := by
  -- The two subgroup actions are restrictions of the ambient `G`-action; expose their values.
  change (w : G) • a = ((v : U) : G) • a
  exact congrArg (· • a) h.symm

/-! ## Restricting an isomorphism to a subgroup -/

variable {K : Type*} [Group K]

/-- The isomorphism of subgroups restricted from an isomorphism of groups carrying the one onto the
other. -/
def Subgroup.congrOfMapEq (e : G ≃* H) {A : Subgroup G} {B : Subgroup H}
    (h : A.map (e : G →* H) = B) : ↥A ≃* ↥B :=
  (e.subgroupMap A).trans (MulEquiv.subgroupCongr h)

@[simp]
theorem Subgroup.coe_congrOfMapEq_apply (e : G ≃* H) {A : Subgroup G} {B : Subgroup H}
    (h : A.map (e : G →* H) = B) (x : ↥A) : (Subgroup.congrOfMapEq e h x : H) = e (x : G) := by
  simp only [Subgroup.congrOfMapEq, MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply,
    MulEquiv.coe_subgroupMap_apply]

@[simp]
theorem Subgroup.coe_congrOfMapEq_symm_apply (e : G ≃* H) {A : Subgroup G} {B : Subgroup H}
    (h : A.map (e : G →* H) = B) (y : ↥B) :
    ((Subgroup.congrOfMapEq e h).symm y : G) = e.symm (y : H) := by
  simp only [Subgroup.congrOfMapEq, MulEquiv.symm_trans_apply, MulEquiv.subgroupCongr_symm_apply,
    MulEquiv.subgroupMap_symm_apply]

-- Not `@[simp]`: with this in the simp set, `Subgroup.coe_congrOfMapEq_symm_apply` above is
-- provable by `simp`, which the `simpNF` linter rejects.

/-! ## Transporting the derived subgroup -/

-- Not `@[simp]`, for the reason given at `Subgroup.congrOfMapEq_symm`.

/-- The image of `H ⊓ f⁻¹(K)` under `f` is the part of `K` inside `f(H)`. -/
@[to_additive /-- The image of `H ⊓ f⁻¹(K)` under an additive homomorphism `f` is the part of `K`
inside `f(H)`. -/]
theorem _root_.Subgroup.map_inf_comap {N : Type*} [Group N]
    (H : Subgroup G) (K : Subgroup N) (f : G →* N) :
    (H ⊓ K.comap f).map f = H.map f ⊓ K := by
  apply SetLike.coe_injective
  simp only [Subgroup.coe_map, Subgroup.coe_inf, Subgroup.coe_comap]
  exact Set.image_inter_preimage f H K

/-- A subgroup `V` lies in the conjugate `gUg⁻¹` of `U` as soon as some map `κ : V → U` sends
each `v` to `g⁻¹ v g`.

The map `κ` only witnesses `g⁻¹ v g ∈ U` for each `v ∈ V`; it need not be a homomorphism or
continuous. -/
theorem _root_.Subgroup.le_map_conj_of_forall_coe_eq (V U : Subgroup G) (g : G) (κ : V → U)
    (hκ : ∀ v : V, (κ v : G) = g⁻¹ * v * g) : V ≤ U.map (MulAut.conj g).toMonoidHom :=
  fun v hv ↦ Subgroup.mem_map.2 ⟨κ ⟨v, hv⟩, (κ ⟨v, hv⟩).property, by simp [hκ, mul_assoc]⟩

/-! ## Transporting a coset space along an isomorphism -/

/-- **Coset spaces transport along an isomorphism.** If `e : G ≃* H` carries `A` onto `B`, then
`G ⧸ A ≃ H ⧸ B`, by `e` on representatives.

Neither subgroup is assumed normal, so this is an equivalence of coset *spaces*.
`QuotientGroup.congr` is the normal case, where the same data upgrades to a `MulEquiv`; it does
not apply to a subgroup like `Γ₁ ∩ gΓ₂g⁻¹`, which is where this is needed. It is the coset-space
companion of `Subgroup.congrOfMapEq` above.

Both subgroups are implicit and pinned by `h`, so neither is named at a use site, unlike
`QuotientGroup.congr`. `QuotientGroup.congrOfMapEq_mk` is the `@[simp]` lemma that computes it on
representatives, and `QuotientGroup.congrOfSurjectiveOfKerLe` below is the version for a map that
is only surjective. -/
def QuotientGroup.congrOfMapEq (e : G ≃* H) {A : Subgroup G} {B : Subgroup H}
    (h : A.map (e : G →* H) = B) : G ⧸ A ≃ H ⧸ B :=
  Quotient.congr e.toEquiv fun a b ↦ by
    simp [← h, QuotientGroup.leftRel_apply, ← map_inv, ← map_mul]

/-- **`QuotientGroup.congrOfMapEq` acts by `e` on representatives**: the transported coset of `a`
is the coset of `e a`.

Downstream this lemma is not optional: `congrOfMapEq` is not `@[expose]`d, so outside this module
the two sides are not definitionally equal and neither `rfl` nor the underlying `Quotient.congr_mk`
closes the goal. `QuotientGroup.congr_mk` is Mathlib's version for *normal* subgroups, where the
equivalence upgrades to a `MulEquiv`. -/
@[simp]
theorem QuotientGroup.congrOfMapEq_mk (e : G ≃* H) {A : Subgroup G} {B : Subgroup H}
    (h : A.map (e : G →* H) = B) (a : G) :
    QuotientGroup.congrOfMapEq e h (QuotientGroup.mk a) = QuotientGroup.mk (e a) := by rfl

end TauCeti

namespace MonoidHom

variable {A B : Type*} [CommGroup A] [Group B]

end MonoidHom
