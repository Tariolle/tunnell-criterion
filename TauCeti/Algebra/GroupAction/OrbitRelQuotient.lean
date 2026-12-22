/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Sigma
public import Mathlib.Algebra.Group.Action.Sum
public import Mathlib.Algebra.Group.Action.TypeTags
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.GroupTheory.GroupAction.Transitive
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Basic.Rel
public import Mathlib.Data.Setoid.Basic
import TauCeti.GroupTheory.Index.Basic
public import Backport.Patch.Mathlib.Algebra.FreeMonoid.Basic
public import Backport.Patch.Mathlib.Algebra.Order.Group.Action
public import Backport.Patch.Mathlib.SetTheory.Cardinal.Finite


/-!
This file records small generic additions to Mathlib's `MulAction.orbitRel.Quotient` API.

* `TauCeti.MulAction.orbitRelQuotientBotEquiv`: the quotient by the trivial subgroup is the
  original space.
* `TauCeti.MulAction.transversalEquivOrbitRelQuotient`: a set meeting every orbit, such that a
  group element carrying one of its points into it fixes that point, is a set of orbit
  representatives.
* `TauCeti.MulAction.mk_eq_iff_mem_orbit_out`: a point lies in an orbit exactly when it lies in
  the orbit of the chosen representative `Quotient.out`.
* `TauCeti.MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq`: two points have the same
  orbit class exactly when one is a translate of the other.
* `TauCeti.MulAction.exists_smul_out_eq`: every point of an orbit is a translate of the chosen
  representative `Quotient.out` of that orbit.
* `TauCeti.MulAction.injOn_quotientMk_slice`: if the slice map `(g, s) ↦ g • σ s` is injective
  on `G × U`, then distinct points of `U` lie in distinct orbits.
* `TauCeti.MulAction.subsingleton_orbitRelQuotient`: a pretransitive action has at most one
  orbit, so its orbit space is finite.
* `TauCeti.MulAction.card_orbitRelQuotient_eq_one`: a pretransitive action on a nonempty type
  has exactly one orbit.
* `TauCeti.MulAction.card_orbitRelQuotient_anti`: if there are finitely many `H`-orbits,
  enlarging the acting subgroup `H` can only decrease the number of orbits.
* `TauCeti.MulAction.orbitRelQuotientMapOfLE_bot_eq_iff`: equality after the bottom-to-`H`
  quotient map is membership in an `H`-orbit.
* `TauCeti.MulAction.orbitRelQuotient_smul_eq_smul_iff_mul_inv_mem`: in a cancellative
  action, two translates `g • x` and `k • x` have the same `H`-orbit class exactly when
  `g * k⁻¹ ∈ H`; this holds for an arbitrary subgroup.
* `TauCeti.MulAction.orbitRelQuotient_smul_eq_base_iff`: in a cancellative action, a
  translate has the same `H`-orbit class as the base point exactly when the translator is in
  `H`.
* `TauCeti.MulAction.orbitRelQuotient_smul_eq_smul_iff_mul_inv_mem_of_mem_normalizer` and
  `TauCeti.MulAction.orbitRelQuotient_smul_eq_smul_iff_normalizerQuotientMk_inv_eq`: if the
  normalizer of `H` acts freely, equality of two translates by elements of `N(H)` in the
  `H`-orbit quotient is `g * k⁻¹ ∈ H`, equivalently equality of the corresponding inverse
  representatives in `N(H) / H`.
* `TauCeti.MulAction.orbitRelQuotientEquivNormalizerQuotientOfNormal`: in a free transitive
  action, the quotient by a normal subgroup is the normalizer quotient `N(H) / H`.
* `TauCeti.MulAction.normalizerOrbitRelQuotientPermHom`: the normalizer action on the
  quotient by `H`-orbits.
* `TauCeti.MulAction.normalizerQuotientOrbitRelQuotientPermHom`: the descended action of
  `N(H) / H` on the quotient by `H`-orbits.
* `Subgroup.normalizerQuotient_isPretransitive_orbitRelQuotient`: if the normalizer
  acts transitively, then the descended `N(H) / H` action on the `H`-orbit quotient is
  transitive.
* `TauCeti.MulAction.normalizerQuotientOrbitRelQuotient_smul_eq_smul_iff`: if the normalizer
  of `H` acts freely, then the descended `N(H) / H` action on the `H`-orbit quotient is free.
* `TauCeti.MulAction.orbitRelQuotientCongr` and `TauCeti.AddAction.orbitRelQuotientCongr`: an
  equivalence carrying one action to another along a group isomorphism induces an equivalence of
  orbit spaces.
* `TauCeti.MulAction.orbitRelQuotientSMulEquiv`: translation by `g` identifies the orbits of a
  subgroup `H` with those of its conjugate `gHg⁻¹`.
* `TauCeti.MulAction.orbitRelQuotientLift`: a `G`-invariant map descends to the orbit space,
  uniquely (`TauCeti.MulAction.eq_orbitRelQuotientLift_iff`). A surjection invariant under a
  generating set bounds the number of orbits from below on a finite type
  (`TauCeti.MulAction.card_le_card_orbitRelQuotient_closure_of_surjective`).
* `TauCeti.MulAction.orbitRelQuotientRec`: a `G`-invariant section of the pullback of a family
  `V` over the orbit space descends to a section of `V`, uniquely
  (`TauCeti.MulAction.eq_orbitRelQuotientRec_iff`), and every section of `V` is the descent of its
  pullback (`TauCeti.MulAction.orbitRelQuotientRec_apply_mk`).
* `MulActionHom.orbitRelQuotientMap` and `AddActionHom.orbitRelQuotientMap`: an equivariant map
  induces a map of orbit spaces, functorially. An injection induces an injection when the
  acting-group map is surjective; its image consists of the orbits meeting the image upstairs.
  Descent is natural along it (`MulActionHom.orbitRelQuotientLift_comp_orbitRelQuotientMap`).
* `SubMulAction.orbitRelQuotientMap`: for an `H`-invariant subset `S` of `X`, the map
  `S / H → X / G` sending an `H`-orbit to its `G`-orbit; it is injective when `S` is a slice for
  `H`, that is when every element of `G` carrying a point of `S` into `S` lies in `H`
  (`SubMulAction.orbitRelQuotientMap_injective`). Then two points of `S` lie in the same `H`-orbit
  exactly when they lie in the same `G`-orbit (`SubMulAction.orbitRel_iff`). If the stabilizer in
  `G` of a point of `S` lies in `H`, its stabilizer in `H` is trivial exactly when its stabilizer in
  `G` is (`SubMulAction.stabilizer_eq_bot_iff`).
* `TauCeti.MulAction.stabilizer_smul_le_iff_of_normal`: whether a point stabilizer lies in a
  normal subgroup depends only on the orbit of the point.
* `TauCeti.MulAction.stabilizer_sigma_mk`: the stabilizer of a sigma point is its fibre
  stabilizer.
* `TauCeti.MulAction.orbitRelQuotientSigmaEquiv`: the orbit space of a componentwise sigma
  action is the sigma type of the fibre orbit spaces.
* `TauCeti.MulAction.orbitRelQuotientSumEquiv`: the orbit space of an action on `X ⊕ Y` is the
  sum of the orbit spaces of `X` and `Y`.
* `TauCeti.MulAction.equivSubgroupOrbitsQuotientGroup_symm_mk` and
  `TauCeti.MulAction.equivSubgroupOrbitsQuotientGroup_mapOfLE`: the representative convention of
  Mathlib's `equivSubgroupOrbitsQuotientGroup` and its naturality in subgroup inclusions.
* `MulAction.orbitRel.Quotient.instMulActionQuotientGroup`: for a normal subgroup `H`, the
  quotient group `G ⧸ H` acts on the space of `H`-orbits by translating representatives
  (`MulAction.orbitRel.Quotient.mk_smul_mk`), and its additive version;
  `Subgroup.orbitRelQuotientEquiv` (and `AddSubgroup.orbitRelQuotientEquiv`) identifies the
  `(G ⧸ N)`-orbits on `N`-orbits with the `G`-orbits, and
  `Subgroup.stabilizer_quotientGroup_orbitRelQuotient_mk`,
  `Subgroup.comap_stabilizer_quotientGroup_orbitRelQuotient_mk`, and
  `Subgroup.card_orbit_quotientGroup_mul_card_orbit_normal` (with their additive versions)
  compute the stabilizer in `G ⧸ N` of an `N`-orbit, its preimage in `G`, and the orbit-size
  factorization across `N`.
* `MulAction.orbitRel.Quotient.instMulActionOfSMulCommClass`: an action commuting with that of
  `K` acts on the space of `K`-orbits by translating representatives
  (`MulAction.orbitRel.Quotient.smul_mk`, `MulAction.orbitRel.Quotient.smul_comp_mk`,
  `MulAction.orbitRel.Quotient.smul_comp_prodMap_mk`), and its additive version.
* `TauCeti.AddAction.orbitRelQuotientEquivMultiplicative` and
  `TauCeti.MulAction.orbitRelQuotientEquivAdditive`: the canonical equivalences of orbit spaces
  identifying an action of `G` with the corresponding action of `Multiplicative G` or `Additive G`.
-/

public section

namespace TauCeti

variable {G X : Type*} [Group G] [MulAction G X]

/-- Translating by elements of `G` that agree modulo the normal subgroup `H` sends points in the
same `H`-orbit to points in the same `H`-orbit. -/
@[to_additive
/-- Translating by elements of `G` that agree modulo the normal subgroup `H` sends points in the
same `H`-orbit to points in the same `H`-orbit. -/]
theorem _root_.Subgroup.orbitRel_smul_smul_of_inv_mul_mem (H : Subgroup G) [H.Normal]
    {g g' : G} {p q : X} (hg : g⁻¹ * g' ∈ H) (hpq : MulAction.orbitRel H X p q) :
    MulAction.orbitRel H X (g • p) (g' • q) := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hpq ⊢
  obtain ⟨⟨h, hh⟩, rfl⟩ := hpq
  refine ⟨⟨g * h * g'⁻¹, ?_⟩, ?_⟩
  · have hk : g * (h * (g⁻¹ * g')⁻¹) * g⁻¹ ∈ H :=
      ‹H.Normal›.conj_mem _ (H.mul_mem hh (H.inv_mem hg)) g
    simpa [mul_assoc] using hk
  · simp [MulAction.subgroup_smul_def, smul_smul, mul_assoc]

/-- **A pretransitive action has at most one orbit**: Mathlib's
`MulAction.pretransitive_iff_subsingleton_quotient` as an instance. In particular the orbit space
is finite. -/
instance MulAction.subsingleton_orbitRelQuotient [MulAction.IsPretransitive G X] :
    Subsingleton (MulAction.orbitRel.Quotient G X) :=
  (MulAction.pretransitive_iff_subsingleton_quotient G X).1 ‹_›

/-- Mathlib's subgroup-orbit quotient equivalence sends the coset of `g` back to the orbit
class of `g⁻¹ • x`. This records the representative convention once, so later lemmas can
rewrite through a named theorem rather than relying directly on definitional equality. -/
@[simp]
lemma MulAction.equivSubgroupOrbitsQuotientGroup_symm_mk
    [MulAction.IsPretransitive G X] [IsCancelSMul G X]
    (H : Subgroup G) (x : X) (g : G) : (MulAction.equivSubgroupOrbitsQuotientGroup x H).symm
        (QuotientGroup.mk (s := H) g) =
      (Quotient.mk'' (g⁻¹ • x) : MulAction.orbitRel.Quotient H X) :=
  rfl

section Congr

variable {H Y : Type*} [Group H] [MulAction H Y]

end Congr

section SMulEquiv

open scoped Pointwise

end SMulEquiv

section Sum

variable {Y : Type*} [MulAction G Y]

/-- **The orbits of an action on a sum are those of the two summands**: `G` acts on `X ⊕ Y`
summandwise, so its orbit space is the sum of the orbit spaces of `X` and `Y`. -/
def MulAction.orbitRelQuotientSumEquiv :
    MulAction.orbitRel.Quotient G (X ⊕ Y) ≃
      MulAction.orbitRel.Quotient G X ⊕ MulAction.orbitRel.Quotient G Y where
  toFun := Quotient.lift (Sum.map Quotient.mk'' Quotient.mk'') <| by
    rintro (x | y) (x' | y') ⟨g, ⟨⟩⟩ <;> simp
  invFun := Sum.elim
    (Quotient.map' Sum.inl fun _ _ ⟨g, hg⟩ ↦ ⟨g, congrArg Sum.inl hg⟩)
    (Quotient.map' Sum.inr fun _ _ ⟨g, hg⟩ ↦ ⟨g, congrArg Sum.inr hg⟩)
  left_inv := by rintro ⟨x | y⟩ <;> rfl
  right_inv := by rintro (q | q) <;> induction q using Quotient.inductionOn' <;> rfl

/-- The inverse of `orbitRelQuotientSumEquiv` sends `Sum.inl` of the orbit of `x` to the orbit of
`Sum.inl x`. -/
@[simp]
theorem MulAction.orbitRelQuotientSumEquiv_symm_inl_mk (x : X) :
    (MulAction.orbitRelQuotientSumEquiv (G := G) (Y := Y)).symm (.inl (Quotient.mk'' x)) =
      Quotient.mk'' (Sum.inl x) :=
  (rfl)

/-- The inverse of `orbitRelQuotientSumEquiv` sends `Sum.inr` of the orbit of `y` to the orbit of
`Sum.inr y`. -/
@[simp]
theorem MulAction.orbitRelQuotientSumEquiv_symm_inr_mk (y : Y) :
    (MulAction.orbitRelQuotientSumEquiv (G := G) (X := X)).symm (.inr (Quotient.mk'' y)) =
      Quotient.mk'' (Sum.inr y) :=
  (rfl)

end Sum

section Sigma

variable {ι : Type*} {Y : ι → Type*} [∀ i, MulAction G (Y i)]

/-- The stabilizer of a point in a sigma type is its stabilizer in its fibre. -/
@[simp]
theorem MulAction.stabilizer_sigma_mk (i : ι) (y : Y i) :
    MulAction.stabilizer G (Sigma.mk i y) = MulAction.stabilizer G y := by
  ext g
  simp

/-- The orbit space of a componentwise sigma action is the sigma type of the fibre orbit
spaces. No transitivity or nonemptiness hypotheses are needed. -/
def MulAction.orbitRelQuotientSigmaEquiv :
    MulAction.orbitRel.Quotient G (Σ i, Y i) ≃ Σ i, MulAction.orbitRel.Quotient G (Y i) where
  toFun := Quotient.lift (fun y ↦ Sigma.mk y.1 (Quotient.mk'' y.2)) <| by
    rintro ⟨i, y⟩ ⟨j, z⟩ ⟨g, hg⟩
    cases congrArg Sigma.fst hg
    exact congrArg (Sigma.mk i) (Quotient.sound ⟨g, by simpa using hg⟩)
  invFun q := Quotient.map' (s₁ := MulAction.orbitRel G (Y q.1))
    (s₂ := MulAction.orbitRel G (Σ i, Y i)) (Sigma.mk q.1)
    (fun _ _ ⟨g, hg⟩ ↦ ⟨g, by simp only [Sigma.smul_mk, hg]⟩) q.2
  left_inv := by rintro ⟨i, y⟩; rfl
  right_inv := by
    rintro ⟨i, q⟩
    induction q using Quotient.inductionOn'
    rfl

/-- The sigma orbit equivalence sends a point to its fibre index and its fibre orbit. -/
@[simp]
theorem MulAction.orbitRelQuotientSigmaEquiv_mk (y : Σ i, Y i) :
    MulAction.orbitRelQuotientSigmaEquiv
        (Quotient.mk'' y : MulAction.orbitRel.Quotient G (Σ i, Y i)) =
      Sigma.mk y.1 (Quotient.mk'' y.2) :=
  (rfl)

end Sigma

section Lift

variable {Y Z : Type*}

variable {f : X → Y} {hf : ∀ (g : G) (x : X), f (g • x) = f x}

end Lift

section Rec

variable {V : MulAction.orbitRel.Quotient G X → Sort*}

variable {t : ∀ x : X, V (Quotient.mk (MulAction.orbitRel G X) x)}
  {ht : ∀ (g : G) (x : X), t (g • x) ≍ t x}

end Rec

end TauCeti

/-! ### The quotient group action on orbits of a normal subgroup -/

namespace MulAction.orbitRel.Quotient

variable {G P : Type*} [Group G] (H : Subgroup G) [MulAction G P] [H.Normal]

/-- The quotient group `G ⧸ H` acts on the space of `H`-orbits by translating representatives. -/
@[to_additive /-- The quotient group `G ⧸ H` acts on the space of `H`-orbits by translating
representatives. -/]
instance instSMulQuotientGroup : SMul (G ⧸ H) (orbitRel.Quotient H P) where
  smul := Quotient.map₂ (· • ·) fun _ _ hg _ _ hpq =>
    H.orbitRel_smul_smul_of_inv_mul_mem (QuotientGroup.leftRel_apply.1 hg) hpq

/-- The action of `G ⧸ H` on `H`-orbits is computed on representatives. -/
@[to_additive (attr := simp) /-- The action of `G ⧸ H` on `H`-orbits is computed on
representatives. -/]
theorem mk_smul_mk (g : G) (p : P) :
    (g : G ⧸ H) • (Quotient.mk'' p : orbitRel.Quotient H P) = Quotient.mk'' (g • p) :=
  rfl

end MulAction.orbitRel.Quotient

namespace Subgroup

variable {G X : Type*} [Group G] [MulAction G X]

section Stabilizer

open MulAction

end Stabilizer

end Subgroup

/-! ### Commuting actions on orbit spaces -/

namespace MulAction.orbitRel.Quotient

variable {L K Z : Type*} [Group K] [MulAction K Z]

/-- An action on `Z` commuting with the action of `K` acts on the space of `K`-orbits, by
translating representatives. -/
@[to_additive /-- An additive action on `Z` commuting with the additive action of `K` acts on the
space of `K`-orbits, by translating representatives. -/]
instance instSMulOfSMulCommClass [SMul L Z] [SMulCommClass L K Z] :
    SMul L (orbitRel.Quotient K Z) where
  smul l := Quotient.map (l • ·) fun _ z' hz ↦ by
    obtain ⟨k, rfl⟩ := MulAction.orbitRel_apply.1 hz
    exact MulAction.orbitRel_apply.2 ⟨k, (smul_comm l k z').symm⟩

/-- The action of a commuting action on `K`-orbits is computed on representatives. -/
@[to_additive (attr := simp) /-- The action of a commuting additive action on `K`-orbits is
computed on representatives. -/]
theorem smul_mk [SMul L Z] [SMulCommClass L K Z] (l : L) (z : Z) :
    l • Quotient.mk (orbitRel K Z) z = Quotient.mk (orbitRel K Z) (l • z) :=
  rfl

end MulAction.orbitRel.Quotient

namespace MulActionHom

open TauCeti

variable {G X : Type*} [Group G] [MulAction G X] {H Y : Type*} [Group H] [MulAction H Y]
  {σ : G → H}

end MulActionHom

namespace SubMulAction

open MulAction

variable {G X : Type*} [Group G] [MulAction G X] {H : Subgroup G} (S : SubMulAction H X)

end SubMulAction

namespace TauCeti

/-! ### Orbit spaces of `Multiplicative` and `Additive` actions -/

end TauCeti
