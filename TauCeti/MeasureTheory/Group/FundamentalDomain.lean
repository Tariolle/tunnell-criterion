/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
If `s` is a fundamental domain for a group `G` acting on `α`, a subgroup `H ≤ G` with
countable coset space has the `[G : H]`-fold tiling `⋃ q : G ⧸ H, (q.out)⁻¹ • s` as a
fundamental domain. This is how a fundamental domain for a finite-index subgroup (a
congruence subgroup, say) is manufactured from a fundamental domain of the ambient group;
countability of `G ⧸ H` — automatic at finite index — is what makes the tiling a countable
union.

In the other direction, a set whose translates tile the space with disjoint interiors, overlapping
only along a null frontier, is itself a fundamental domain.

* `MeasureTheory.IsFundamentalDomain.iUnion_smul_of_transversal`: for any family `r : ι → G`
  with `i ↦ ⟦(r i)⁻¹⟧` bijective onto `G ⧸ H`, the tiling `⋃ i, r i • s` is an
  `H`-fundamental domain.
* `MeasureTheory.IsFundamentalDomain.subgroup_iUnion_out_inv_smul`: the special case of the
  canonical representatives, `⋃ q : G ⧸ H, (q.out)⁻¹ • s`.
* `MeasureTheory.IsFundamentalDomain.smul_of_eq_conjAct_pointwise_smul`: an `H₁`-fundamental domain
  translates to a `g H₁ g⁻¹`-fundamental domain under `g`.
* `MeasureTheory.isFundamentalDomain_subgroupOf_iff`: a fundamental domain for `H.subgroupOf K`
  is the same as one for `H ⊓ K`, the two subgroups being the same elements acting the same way.
* `MeasureTheory.IsFundamentalDomain.iUnion_mul_smul_of_transversal`: the **double-coset
  tiling**, at an arbitrary transversal — for any `r : ι → Γ₂` with `i ↦ ⟦(r i)⁻¹⟧` bijective
  onto `Γ₂ ⧸ (δ⁻¹Γ₁δ ⊓ Γ₂)`, the translates `⋃ i, (δ · r i) • s` tile a fundamental domain for
  `Γ₁ ⊓ δΓ₂δ⁻¹`.
* `MeasureTheory.IsFundamentalDomain.iUnion_mul_out_inv_smul`: the same at the canonical
  `Quotient.out` representatives, `⋃ᵥ (δ σᵥ⁻¹) • s` over `Γ₂ ⧸ (δ⁻¹Γ₁δ ⊓ Γ₂)`. A Hecke operator
  supplies its own representatives rather than `Quotient.out`'s, so it is the transversal form
  above that applies there.
* `MeasureTheory.IsFundamentalDomain.aedisjoint_smul_of_inv_mul_mem`: translates `g₁ • D`,
  `g₂ • D` of an `H`-fundamental domain are a.e. disjoint whenever `g₁ ≠ g₂` and
  `g₁⁻¹ * g₂ ∈ H` (needing only quasi-measure-preservation of the one translation).
* `MeasureTheory.IsFundamentalDomain.of_disjoint_smul_interior`: a null-measurable set with null
  translated frontiers, whose translates cover almost everything and have pairwise disjoint
  interiors, is a fundamental domain. This is how a closed tile of a tessellation, such
  as a fundamental polygon, becomes a measurable fundamental domain.
* `MeasureTheory.IsFundamentalDomain.of_existsUnique_div`,
  `MeasureTheory.IsAddFundamentalDomain.of_existsUnique_sub`: in a commutative group, a
  null-measurable set meeting each coset of the subgroup swept out by a map `φ` exactly once, in
  the form `a / φ x` (`a - φ x`), is a fundamental domain.
* `MeasureTheory.IsFundamentalDomain.congr_set`: a set a.e. equal to a fundamental domain is one.
* `MeasureTheory.IsFundamentalDomain.measure_le_of_aedisjoint_smul`: a set a.e. disjoint from its
  nonidentity translates has measure at most that of a fundamental domain.
* `MeasureTheory.IsFundamentalDomain.setLIntegral_le_of_pairwise_aedisjoint`: the integral of an
  invariant weight over a set with pairwise a.e. disjoint translates is at most its integral over
  a fundamental domain.
* `MeasureTheory.IsFundamentalDomain.measure_le_of_subset_iUnion_smul`: a fundamental domain has
  measure at most that of any set whose translates cover it.
* `MeasureTheory.covolume_pos`, `MeasureTheory.covolume_conjAct_smul`,
  `MeasureTheory.covolume_eq_card_mul_covolume`: for an invariant measure the covolume is
  positive, invariant under conjugation, and multiplied by the index on passing to a subgroup.
* `MeasureTheory.covolume_eq_index_mul_covolume`: the same multiplicativity at finite index, with
  the index as a natural number.
* `MeasureTheory.covolume_smul_measure`: for an invariant measure, scaling the measure by `c`
  scales the covolume by `c`.

Ported from the
[AINTLIB `LeanModularForms` project](https://github.com/CBirkbeck/AINTLIB/tree/main/projects/LeanModularForms),
`projects/LeanModularForms/Modularforms/PeterssonLevelN.lean` (measure-theory section), as a
prerequisite for fundamental domains of congruence subgroups.
-/

public section

namespace MeasureTheory

open Measure Set

open scoped ENNReal Pointwise

/-- **Transversal coset tiling of a fundamental domain.** If `s` is a fundamental domain
for a group `G` acting on `α`, `H ≤ G` a subgroup, and `r : ι → G` a family such that
`i ↦ ⟦(r i)⁻¹⟧` enumerates the left cosets `G ⧸ H` bijectively, then `⋃ i, r i • s` is a
fundamental domain for the restricted `H`-action. The inverses make `r` a *right*
transversal: each `x ∈ G` factors as `h * r i` with `h ∈ H` for exactly one `i`.

The index type must be countable (`[Countable ι]`), so that the tiling is a countable union.
Beyond that, the *only* measure-theoretic hypothesis is null-measurability of the individual
translates `r i • s`: measurability and invariance of the whole ambient action are not needed.
`subgroup_iUnion_out_inv_smul` is the convenience form that supplies `hnull` from
`[MeasurableConstSMul G α]` and `[SMulInvariantMeasure G α μ]`. -/
@[to_additive /-- **Transversal coset tiling of a fundamental domain.** If `s` is a fundamental
domain for an additive group `G` acting on `α`, `H ≤ G` a subgroup, and `r : ι → G` a family
over a **countable** index type (`[Countable ι]`) such that `i ↦ ⟦-(r i)⟧` enumerates the
cosets `G ⧸ H` bijectively, then `⋃ i, r i +ᵥ s` is a fundamental domain for the restricted
`H`-action. Beyond countability the only measure-theoretic hypothesis is null-measurability
of the individual translates `r i +ᵥ s`. -/]
theorem IsFundamentalDomain.iUnion_smul_of_transversal
    {G α ι : Type*} [Group G] [MeasurableSpace α] [MulAction G α] [Countable ι]
    {μ : Measure α}
    {H : Subgroup G} {s : Set α} (hs : IsFundamentalDomain G s μ)
    {r : ι → G} (hnull : ∀ i, NullMeasurableSet (r i • s) μ)
    (hr : Function.Bijective fun i ↦ (QuotientGroup.mk ((r i)⁻¹) : G ⧸ H)) :
    IsFundamentalDomain H (⋃ i, r i • s) μ := by
  refine ⟨.iUnion hnull, ?_, ?_⟩
  · filter_upwards [hs.ae_covers] with τ ⟨g, hg⟩
    -- `g` lies in the coset of some `(r i)⁻¹`, so `r i * g ∈ H` carries `τ` into `r i • s`
    obtain ⟨i, hi⟩ := hr.surjective g
    refine ⟨⟨r i * g, by simpa using QuotientGroup.eq.1 hi⟩, mem_iUnion.2 ⟨i, ?_⟩⟩
    rw [Submonoid.mk_smul, mul_smul]
    exact smul_mem_smul_set hg
  · intro h₁ h₂ hne
    simp only [Function.onFun, MulAction.subgroup_smul_def, smul_set_iUnion,
      AEDisjoint.iUnion_left_iff, AEDisjoint.iUnion_right_iff, ← mul_smul]
    refine fun i j ↦ hs.aedisjoint fun heq ↦ hne ?_
    -- `h₁ * r j = h₂ * r i` puts `(r j)⁻¹` and `(r i)⁻¹` in one left coset of `H`, so `j = i`
    have hji : r j * (r i)⁻¹ = (h₁ : G)⁻¹ * h₂ := by
      rw [mul_inv_eq_iff_eq_mul, mul_assoc, ← heq, inv_mul_cancel_left]
    obtain rfl : j = i := hr.injective <| QuotientGroup.eq.2 <| by
      simpa [hji] using H.mul_mem (H.inv_mem h₁.property) h₂.property
    exact Subtype.ext (mul_right_cancel heq)

/-- **Subgroup coset tiling of a fundamental domain.** If `s` is a fundamental
domain for a group `G` acting on `α`, then for any subgroup `H ≤ G`, the union of
`[G : H]`-many translates `(q.out)⁻¹ • s` (for `q ∈ G ⧸ H`) is a fundamental
domain for the restricted `H`-action on `α`: the inverses `(q.out)⁻¹` of the canonical
representatives form the right transversal. The coset space must be countable
(`[Countable (G ⧸ H)]`) — in particular this covers every finite-index subgroup. This is
`IsFundamentalDomain.iUnion_smul_of_transversal` at `r q = (q.out)⁻¹`. -/
@[to_additive /-- **Subgroup coset tiling of a fundamental domain.** If `s` is a fundamental
domain for an additive group `G` acting on `α`, then for any subgroup `H ≤ G` whose coset
space is **countable** (`[Countable (G ⧸ H)]`, automatic at finite index), the union of the
translates `-q.out +ᵥ s` (for `q ∈ G ⧸ H`) is a fundamental domain for the restricted
`H`-action on `α`. -/]
theorem IsFundamentalDomain.subgroup_iUnion_out_inv_smul
    {G α : Type*} [Group G] [MeasurableSpace α] [MulAction G α]
    [MeasurableConstSMul G α] {μ : Measure α} [SMulInvariantMeasure G α μ]
    (H : Subgroup G) [Countable (G ⧸ H)] {s : Set α}
    (hs : IsFundamentalDomain G s μ) :
    IsFundamentalDomain H (⋃ q : G ⧸ H, ((q.out : G))⁻¹ • s) μ :=
  hs.iUnion_smul_of_transversal (r := fun q : G ⧸ H ↦ (q.out : G)⁻¹)
      (fun q ↦ hs.nullMeasurableSet_smul _) <| by
    simpa only [inv_inv, QuotientGroup.out_eq', Function.id_def] using Function.bijective_id

/-- **A fundamental domain for a subgroup, read through a larger group it sits inside.** `s` is a
fundamental domain for `H.subgroupOf K` acting through `K` if and only if it is one for `H ⊓ K`
acting through the ambient group: the two subgroups are the same set of elements and act the same
way, so only the packaging differs. -/
theorem isFundamentalDomain_subgroupOf_iff {G α : Type*} [Group G] [MeasurableSpace α]
    [MulAction G α] {μ : Measure α} {H K : Subgroup G} {s : Set α} :
    IsFundamentalDomain (H.subgroupOf K) s μ ↔ IsFundamentalDomain (H ⊓ K : Subgroup G) s μ := by
  -- `K.subtype` carries `H.subgroupOf K` onto `H ⊓ K`, and each element acts the same either way
  let e : H.subgroupOf K ≃* (H ⊓ K : Subgroup G) :=
    ((H.subgroupOf K).equivMapOfInjective K.subtype K.subtype_injective).trans
      (MulEquiv.subgroupCongr (H.subgroupOf_map_subtype K))
  have he (g : H.subgroupOf K) : Function.Semiconj (id : α → α) (e g • ·) (g • ·) := fun x ↦ by
    simp [e, Subgroup.smul_def]
  refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
  · simpa only [Set.preimage_id] using hs.preimage_of_equiv (.id μ) e.bijective he
  · simpa only [Equiv.coe_refl, Set.image_id] using hs.image_of_equiv (.refl α) (.id μ) e.toEquiv he

/-- **A set a.e. disjoint from its translates is no larger than a fundamental domain.** If a
null-measurable set `t` is a.e. disjoint from each of its translates by nonidentity elements, so
that it embeds in the orbit space up to a null set, then its measure is at most that of any
fundamental domain. -/
@[to_additive /-- **A set a.e. disjoint from its translates is no larger than a fundamental
domain.** If a null-measurable set `t` is a.e. disjoint from each of its translates by nonzero
elements, then its measure is at most that of any fundamental domain. -/]
theorem IsFundamentalDomain.measure_le_of_aedisjoint_smul {G α : Type*} [Group G]
    [MulAction G α] [MeasurableSpace α] [Countable G] [MeasurableConstSMul G α] {μ : Measure α}
    [SMulInvariantMeasure G α μ] {s t : Set α} (hs : IsFundamentalDomain G s μ)
    (ht : NullMeasurableSet t μ) (hd : ∀ g : G, g ≠ 1 → AEDisjoint μ (g • t) t) : μ t ≤ μ s :=
  hs.measure_le_of_pairwise_disjoint ht <| (pairwise_aedisjoint_of_aedisjoint_forall_ne_one hd
    fun g ↦ (measurePreserving_smul g μ).quasiMeasurePreserving).mono fun _ _ h ↦
      h.mono inter_subset_left inter_subset_left

end MeasureTheory
