/-
Copyright (c) 2024 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.NumberTheory.HeckeRing.Defs
public import Mathlib.GroupTheory.Index
public import TauCeti.Algebra.Group.Subgroup.Map
import Mathlib.Tactic.Group
public import Backport.Patch.Mathlib.GroupTheory.Index


/-!
Basic API for the double cosets `HeckeCoset` indexing a Hecke coset module, following
[Shimura][shimura1971], Chapter 3. This file provides representatives of double cosets, the
characterisation of when two elements give the same double coset, and the quotient
`Γ₁ ⧸ (Γ₁ ∩ gΓ₂g⁻¹)` indexing the left cosets inside a double coset `Γ₁gΓ₂`, which is used to
define the Hecke product in later files and is finite for a Hecke triple. It also houses
the basis-element API of the coset module: `HeckeCosetModule.single` with its evaluation,
summation, and additivity laws, the `induction_linear` principle, and the transported
`Module` instance — placed at this layer so every later file (convolution, one, and the
coset actions) can build on one shared vocabulary. Finally it defines the degree of a
double coset, the number of left cosets in its decomposition, together with its
relative-index form, since that count is read straight off `DecompQuotient`.

The coset vocabulary is vendored from mathlib4 PR
[#41253](https://github.com/leanprover-community/mathlib4/pull/41253) (Chris Birkbeck). The
degree section is instead ported from the AINTLIB `LeanModularForms` project
(`LeanModularForms/HeckeRIngs/AbstractHeckeRing/Degree.lean`, Chris Birkbeck,
<https://github.com/CBirkbeck/AINTLIB/tree/main/projects/LeanModularForms>).

* `HeckeCoset.toSet`: the underlying set `H₁gH₂` of a double coset.
* `HeckeCoset.rep`: a chosen representative in `Δ`.
* `HeckeCoset.map`: functoriality in the triple `(Δ, H₁, H₂)` along inclusions — widening the
  coefficient subgroups can only merge double cosets, never split them. Its computation rule is
  `map_mk` and its functor laws are `map_id` and `map_map`; `HeckeRing.GL2.toLevelOneCoset`
  (`HeckeRing/GL2/Gamma0/CosetMap.lean`) is its `Γ₀`-specialisation.
* `HeckeCoset.restrict` and `HeckeCoset.restrictEquiv`: a Hecke coset re-read over a subgroup
  `H` containing its whole triple, and the resulting equivalence of quotients. Where
  `HeckeCoset.map` moves a coset along inclusions *within* a fixed ambient group, these move it
  *between* ambient groups — the case a theorem needs when it is applied along a homomorphism
  defined only on a subgroup.
* `DoubleCoset.DecompQuotient`: the quotient `Γ₁ ⧸ (Γ₁ ∩ gΓ₂g⁻¹)` indexing the left cosets
  in `Γ₁gΓ₂`; finite for a Hecke triple. Its mirror `DecompQuotient Γ₂ Γ₁ g⁻¹` indexes the
  right cosets `Γ₁a`, and is finite too.
* `DoubleCoset.decompQuotientEquivMapOfInjective`: that quotient transported along an injective
  homomorphism, with `DoubleCoset.map_subgroupOf_smul` for the subgroup underneath it;
  `DoubleCoset.decompQuotientEquivMap` (`HeckeRing/Multiplicity/Equiv.lean`) is its special case
  at an isomorphism.
* `DoubleCoset.decompQuotientEquivMapOfKerInfLe`: the same transport **without** injectivity,
  under an ambient subgroup `H` containing `Γ₂` and receiving `g⁻¹ Γ₁ g`, and
  `φ.ker ⊓ H ≤ Γ₂`. The target element is supplied by an equation `hd : φ g = d`, so a consumer
  holding `(φ g)⁻¹` rather than `φ g⁻¹` needs no type transport of its own. This is the version a
  fundamental-domain statement needs: the group that acts
  faithfully on `ℍ` is a *quotient*, so the homomorphism reaching it is deliberately non-injective,
  and the kernel is absorbed by the denominator instead.
* `DoubleCoset.decompQuotientEquivOfInf`: bijection `DecompQuotient H H g ≃ DecompQuotient H' H' g`
  for `g ∈ P` when `H = H' ⊓ P` meets every left coset of `H' ∩ g H' g⁻¹` in `H'`.
* `HeckeCosetModule.single`: the basis element `b • [D]` of the Hecke coset module, with
  `single_apply`, `sum_single_index`, `smul_single_one`, `single_add`, `induction_linear`,
  and the `Module R` instance `HeckeCosetModule.instModule`.
* Pointwise evaluation of the coset module: `zero_apply`, `add_apply`, `smul_apply`,
  `mem_support_iff`, `notMem_support_iff`, `sum_def`, `sum_apply` and `sum_smul_index`, and the
  basis expansion `eq_sum_smul_single`.
  `HeckeCosetModule` is a `def` over `Finsupp` carrying transported instances, so Mathlib's
  `Finsupp` evaluation lemmas hold *definitionally* — they can be applied in term mode — but
  `rw`, `simp` and `grind` match syntactically and so cannot see through the wrapper. These
  restatements are what makes those facts usable tactically.

  In particular these do not compete with their `Finsupp` originals: at this type
  `simp [Finsupp.mem_support_iff]` reports the argument as unused and `simp [Finsupp.add_apply]`
  makes no progress, because neither left-hand side matches through the wrapper. The wrapper
  restatement is the only form `simp` can apply.
* `HeckeCoset.degree`: the number of left cosets in the decomposition of a double coset,
  with `degree_eq_relIndex` and `degree_mk` presenting it as a relative index,
  `degree_eq_natCard_decompQuotient` as the (hypothesis-free) count of that quotient, and
  `degree_one` the identity coset.

* `HeckeCoset.eq_iff`: `mk H₁ H₂ g = mk H₁ H₂ h ↔ H₁gH₂ = H₁hH₂`, with `HeckeCoset.mk_congr_val`
  when `g` and `h` have the same underlying element of `G` and `HeckeCoset.rep_map_mem_doubleCoset`
  for chosen representatives of mapped cosets.
* `HeckeCoset.toSet_injective`: a double coset is determined by its underlying set.
* `DoubleCoset.doubleCoset_eq_iUnion_rightCosets` and
  `DoubleCoset.op_mul_out_inv_smul_injective`: Shimura's decomposition `Γ₁gΓ₂ = ⊔ᵥ Γ₁(gτᵥ⁻¹)`
  into *right* cosets, indexed without repetition by `DecompQuotient Γ₂ Γ₁ g⁻¹` — the mirror of
  `DoubleCoset.doubleCoset_eq_iUnion_leftCosets` and `mk_out_mul_injective`.
* `DoubleCoset.doubleCoset_eq_iUnion_rightCosets_of_forall_exists`: a criterion for a supplied
  family of right-coset representatives to cover a double coset.
* `DoubleCoset.rightCosetRep_mem`, `DoubleCoset.exists_mem_out_mul_inv_eq_mul_rightCosetRep` and
  `DoubleCoset.exists_bijective_rightCosetRep_smul_eq`: the representatives `δ τᵥ⁻¹` lie in any
  submonoid containing `δ` and `Γ₂`; an element `δ h₂⁻¹` of the double coset is a `Γ₁`-multiple of
  the representative of `h₂`'s class; and any family of representatives of the right cosets is
  matched with the chosen one by a bijection — the coset bookkeeping every operator built by
  summing over the decomposition (slash sums, Hecke sums on a representation) reindexes with.
* `DoubleCoset.card_filter_eq_of_rightCosetRep_smul_eq`: a family naming each right coset of the
  double coset exactly `m` times has exactly `m` members over each chosen representative — the
  counting half of collapsing such a sum to `m •` the operator.
* `DoubleCoset.doubleCoset_mul_doubleCoset_eq_iUnion_rightCosets`: Shimura's covering identity —
  the products `aᵢbⱼ` of two families of right-coset representatives cover the product set
  `Γ₁δ₁Γ₂ · Γ₂δ₂Γ₃`, though not without repetition.
* `IsHeckeTriple.commensurable_conjAct_inv_left`, and the `Finite` instance beside it: that
  right-coset index is finite, the mirror of the `Fintype` instance on `DecompQuotient H₁ H₂ g`.
* `HeckeCoset.restrict_bijective`, with `HeckeCoset.restrict_injective` and
  `HeckeCoset.restrict_surjective`: restriction loses nothing — the double cosets of `Δ` and those
  of `Δ.comap H.subtype` are the same objects described twice.

* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971]
-/

public section

open DoubleCoset Subgroup
open scoped Pointwise

variable {G : Type*} [Group G]

namespace HeckeCoset

variable {Δ : Submonoid G} {H₁ H₂ : Subgroup G}

/-- The underlying set `H₁gH₂` of a double coset, well-defined on the quotient.

The `@[simp]` lemma `toSet_mk` evaluates it at a representative and `toSet_eq_doubleCoset_rep` at
the chosen `rep`. Mathlib's `DoubleCoset.quotToDoubleCoset` is the analogue for the double cosets
of the whole group `G` rather than of the submonoid `Δ`. -/
def toSet (D : HeckeCoset Δ H₁ H₂) : Set G :=
  Quotient.lift (fun g : Δ ↦ doubleCoset (g : G) H₁ H₂) (fun _ _ h ↦ h) D

/-- The chosen representative in `Δ` of a double coset `D`, picked by `Quotient.out`: it lies
in `D.toSet` (`rep_mem`), and `mk_rep` recovers `D` from it. The choice is arbitrary —
`(mk H₁ H₂ w).rep` need not be `w`; it only spans the same double coset (`doubleCoset_rep_mk`). -/
noncomputable def rep (D : HeckeCoset Δ H₁ H₂) : Δ := Quotient.out D

/-- The chosen representative of a double coset `D` is `Quotient.out D`. -/
-- Deliberately not `@[simp]`: `mk_rep` is the `simp` normal form eliminating `rep`, and its
-- left-hand side matches on `rep` itself. `rep` is not `@[expose]`d, so importing modules cannot
-- reach this by `rfl`; rewriting along it, in either direction, is how they move between `rep`
-- and the `Quotient.out` form Mathlib's quotient API is stated in.
theorem rep_def (D : HeckeCoset Δ H₁ H₂) : D.rep = Quotient.out D := (rfl)

/-- The double coset of a chosen representative is the double coset it was chosen from. -/
-- The `simp` normal form eliminating `rep`. Mathlib's `Quotient.out_eq'` is the same fact one
-- level down, but matches on `Quotient.mk''` and `Quotient.out` rather than the `mk` and `rep`
-- wrappers, so it is not a substitute here.
@[simp] lemma mk_rep (D : HeckeCoset Δ H₁ H₂) : mk H₁ H₂ D.rep = D := Quotient.out_eq' D

/-- Two elements of `Δ` define the same `HeckeCoset` iff their double cosets coincide.

The right-hand side is an equality of subsets of the ambient group `G`, so `g` and `h` are
identified through elements of `H₁` and `H₂` that need not lie in `Δ`. Use
`HeckeCoset.mk_eq_mk_of_mem` for the one-directional form starting from a membership. -/
lemma eq_iff {g h : Δ} : mk H₁ H₂ g = mk H₁ H₂ h ↔ doubleCoset (g : G) H₁ H₂ =
    doubleCoset (h : G) H₁ H₂ := Quotient.eq

/-- The underlying set of the double coset of `g` is `H₁gH₂`.

For an arbitrary double coset, rather than an explicit `mk H₁ H₂ g`, use
`toSet_eq_doubleCoset_rep`. -/
-- Evaluates `toSet` at an explicit representative, which is how concrete coset calculations
-- present a double coset.
@[simp] lemma toSet_mk (g : Δ) : toSet (mk H₁ H₂ g) = doubleCoset (g : G) H₁ H₂ := (rfl)

/-- The underlying set of a double coset is the double coset of its chosen representative.

For an explicit `mk H₁ H₂ g` use `toSet_mk` instead; `rep_mem` is the membership fact this
yields. -/
-- Deliberately not `@[simp]`: the `rep` its right-hand side introduces is matched by neither
-- `mk_rep` nor `doubleCoset_rep_mk`.
lemma toSet_eq_doubleCoset_rep (D : HeckeCoset Δ H₁ H₂) :
    D.toSet = doubleCoset (D.rep : G) H₁ H₂ := by rw [← toSet_mk, mk_rep]

/-- A double coset is determined by its underlying set.

This is `eq_iff` read at the level of double cosets rather than of representatives; the `Iff` form
`D₁.toSet = D₂.toSet ↔ D₁ = D₂` is `toSet_injective.eq_iff`. -/
lemma toSet_injective : Function.Injective (toSet : HeckeCoset Δ H₁ H₂ → Set G) :=
  Quotient.ind₂ fun a b h ↦ eq_iff.mpr (by rwa [← toSet_mk a, ← toSet_mk b])

/-- The chosen representative of a double coset lies in its underlying set.

The membership form of `toSet_eq_doubleCoset_rep`, for an arbitrary double coset. At an explicit
`mk H₁ H₂ w`, use `rep_mk_mem_doubleCoset` instead. -/
lemma rep_mem (D : HeckeCoset Δ H₁ H₂) : (D.rep : G) ∈ D.toSet :=
  D.toSet_eq_doubleCoset_rep ▸ mem_doubleCoset_self H₁ H₂ _

/-- The chosen representative of `mk H₁ H₂ w` lies in the double coset of `w`.

The `toSet`-evaluated form of `rep_mem` at an explicit `mk H₁ H₂ w`. Its mirror
`mem_doubleCoset_rep_mk` states the same relation with the two elements exchanged: `w` left of
the `∈` and the representative inside the `doubleCoset`. -/
-- Only this one survives `simp`: the `@[simp]` lemma `doubleCoset_rep_mk` matches on the double
-- coset *of* the representative, which does not occur here.
lemma rep_mk_mem_doubleCoset (w : Δ) :
    (((mk H₁ H₂ w).rep : Δ) : G) ∈ doubleCoset (w : G) H₁ H₂ := by
  simpa only [toSet_mk] using rep_mem (mk H₁ H₂ w)

/-- **`mk` and `rep` name the same double coset**: the chosen representative of `mk H₁ H₂ w`
spans the double coset `w` was taken from.

The cancellation holds only inside `doubleCoset`: `(mk H₁ H₂ w).rep = w` is false in general, as
the representative is chosen arbitrarily from the coset. `mem_doubleCoset_rep_mk` and
`rep_mk_mem_doubleCoset` are its membership forms. -/
-- The second `@[simp]` rule eliminating `rep`, and no competition with `mk_rep`: that one cancels
-- `mk` applied to a `rep`, this one `rep` applied to a `mk`.
@[simp] lemma doubleCoset_rep_mk (w : Δ) :
    doubleCoset (((mk H₁ H₂ w).rep : Δ) : G) H₁ H₂ = doubleCoset (w : G) H₁ H₂ :=
  doubleCoset_eq_of_mem (rep_mk_mem_doubleCoset w)

/-- `w` lies in the double coset of the chosen representative of `mk H₁ H₂ w`.

The mirror of `rep_mk_mem_doubleCoset`, which places the representative left of the membership and
`w` inside the double coset; both hold because `doubleCoset_rep_mk` identifies the two sets. -/
-- Use in term position: the conclusion is deliberately not in `simp` normal form, since the
-- `@[simp]` lemma `doubleCoset_rep_mk` rewrites it back to `mem_doubleCoset_self`.
lemma mem_doubleCoset_rep_mk (w : Δ) : (w : G) ∈ doubleCoset (((mk H₁ H₂ w).rep : Δ) : G) H₁ H₂ :=
  (doubleCoset_rep_mk w).symm ▸ mem_doubleCoset_self H₁ H₂ _

/-- `mk H₁ H₂ g₁ = mk H₁ H₂ g₂` when `g₁` lies in the double coset of `g₂`.

The one-directional form of `eq_iff`, starting from a membership rather than an equality of sets.
The membership is between the images in `G`, so call sites typically supply it as
`DoubleCoset.mem_doubleCoset.mpr ⟨l, hl, r, hr, _⟩` after unfolding any `Δ`-side coercion.
Mathlib's `DoubleCoset.mk_eq_of_doubleCoset_eq` does not cover this: its conclusion lands in the
double coset quotient of all of `G`, not in `HeckeCoset Δ H₁ H₂`. -/
lemma mk_eq_mk_of_mem {g₁ g₂ : Δ} (h : (g₁ : G) ∈ doubleCoset (g₂ : G) H₁ H₂) :
    mk H₁ H₂ g₁ = mk H₁ H₂ g₂ :=
  eq_iff.mpr (doubleCoset_eq_of_mem h)

section Map

variable {Δ' : Submonoid G} {H₁' H₂' : Subgroup G}

variable {Δ'' : Submonoid G} {H₁'' H₂'' : Subgroup G}

end Map

/-- Induction: to prove something for all double cosets, prove it for `mk H₁ H₂ g`. -/
protected lemma induction {motive : HeckeCoset Δ H₁ H₂ → Prop}
    (h : ∀ g : Δ, motive (mk H₁ H₂ g)) :
    ∀ D, motive D :=
  Quotient.ind' h

variable {H : Subgroup G}

@[simp] lemma toSet_one : toSet (1 : HeckeCoset Δ H H) = (H : Set G) := by
  -- `toSet 1` unfolds to the set product `↑H * {1} * ↑H`; `change` states it so that the
  -- pointwise set lemmas apply (there is no rewriting lemma through the quotient here)
  change (H : Set G) * {(1 : G)} * H = (H : Set G)
  rw [Subgroup.subgroup_mul_singleton H.one_mem, coe_mul_coe]

lemma rep_one_mem : (rep (1 : HeckeCoset Δ H H) : G) ∈ H := by
  simpa using rep_mem (1 : HeckeCoset Δ H H)

/-! ### Restriction to a smaller ambient group

`map` above moves a Hecke coset along inclusions *within a fixed* `G`. This moves one **between
ambient groups**: when the whole triple `(Δ, H₁, H₂)` lies inside a subgroup `H`, the double
cosets are the same sets read inside `↥H`, so the quotient is the same quotient.

Why it is wanted: a theorem quantified over the ambient group is applied along a homomorphism out
of that group, and the available homomorphisms are frequently defined only on a subgroup — the
motivating case being `TauCeti.ratPosToPSL2R`, whose source is `GL(2, ℚ)⁺`, while the Hecke cosets
of interest live in `GL (Fin 2) ℚ`. -/

-- The two subgroups are written `Hᵢ.subgroupOf H` rather than `Hᵢ.comap H.subtype` because
-- `Subgroup.comap_subtype` is a `simp` lemma rewriting the latter to the former: only the
-- `subgroupOf` spelling is in simp normal form, which is what lets the computation rules below
-- carry `@[simp]`. The two are definitionally equal, so every proof here is still `rfl`; the
-- parentheses in `:= (rfl)` remain load-bearing, since `restrict` itself is not `@[expose]`d.
-- `Δ` keeps `comap`: it is a `Submonoid`, and `Submonoid` has no `subgroupOf`.

end HeckeCoset

namespace DoubleCoset

/-- The decomposition quotient `Γ₁ ⧸ (Γ₁ ∩ gΓ₂g⁻¹)`, indexing the left cosets of `Γ₂` inside
the double coset `Γ₁gΓ₂`; see `DoubleCoset.doubleCoset_eq_iUnion_leftCosets`. -/
abbrev DecompQuotient (Γ₁ Γ₂ : Subgroup G) (g : G) :=
  Γ₁ ⧸ (ConjAct.toConjAct g • Γ₂).subgroupOf Γ₁

instance (Γ₁ Γ₂ : Subgroup G) (g : G) : Nonempty (DecompQuotient Γ₁ Γ₂ g) :=
  ⟨QuotientGroup.mk 1⟩

/-- The left cosets `σᵢ g Γ₂` of the decomposition of `Γ₁gΓ₂` are pairwise distinct: the map
`i ↦ σᵢ g Γ₂` into `G ⧸ Γ₂` is injective. -/
lemma mk_out_mul_injective (Γ₁ Γ₂ : Subgroup G) (g : G) :
    Function.Injective fun i : DecompQuotient Γ₁ Γ₂ g ↦ (((i.out : G) * g : G) : G ⧸ Γ₂) := by
  intro i j hij
  simp only [QuotientGroup.eq] at hij
  rw [← QuotientGroup.out_eq' i, ← QuotientGroup.out_eq' j, QuotientGroup.eq,
    Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
      ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, inv_inv]
  simpa [mul_assoc] using hij

open scoped Pointwise in
/-- The conjugation criterion for the stabilizer subgroup indexing `DecompQuotient`: an element
of `(ConjAct.toConjAct g • H₂).subgroupOf H₁` conjugates by `g` into `H₂`. -/
lemma conj_mem_of_stabilizer {H₁ H₂ : Subgroup G} (g : G)
    (n : (ConjAct.toConjAct g • H₂).subgroupOf H₁) : g⁻¹ * (n : G) * g ∈ H₂ := by
  have hn := n.property
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
    ConjAct.smul_def] at hn
  simpa [ConjAct.ofConjAct_toConjAct] using hn

open scoped Pointwise in
/-- **The stabilizer indexing the decomposition transports along an injective homomorphism**:
the image of `(gΓ₂g⁻¹) ∩ Γ₁` inside `φ(Γ₁)` is `(φ(g) φ(Γ₂) φ(g)⁻¹) ∩ φ(Γ₁)`. Injectivity is what
gives the inclusion that is not formal: an element of `φ(Γ₁)` conjugating into `φ(Γ₂)` must come
from one of `Γ₁` conjugating into `Γ₂`. -/
lemma map_subgroupOf_smul {G' : Type*} [Group G'] (φ : G →* G') (hφ : Function.Injective φ)
    (Γ₁ Γ₂ : Subgroup G) (g : G) :
    ((ConjAct.toConjAct g • Γ₂).subgroupOf Γ₁).map
        (Subgroup.equivMapOfInjective Γ₁ φ hφ : Γ₁ →* (Γ₁.map φ)) =
      (ConjAct.toConjAct (φ g) • (Γ₂.map φ)).subgroupOf (Γ₁.map φ) := by
  ext x
  simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf,
    Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def,
    ConjAct.ofConjAct_toConjAct, ConjAct.ofConjAct_inv, inv_inv]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨g⁻¹ * (y : G) * g, hy, by
      simp [Subgroup.coe_equivMapOfInjective_apply, mul_assoc]⟩
  · rintro ⟨z, hz, hzx⟩
    obtain ⟨y, hy, hyx⟩ := x.property
    have hzy : z = g⁻¹ * y * g := hφ (by rw [hzx, ← hyx]; simp [mul_assoc])
    exact ⟨⟨y, hy⟩, hzy ▸ hz, Subtype.ext (by simpa [Subgroup.coe_equivMapOfInjective_apply])⟩

/-- **The decomposition quotient transports along an injective homomorphism.** For `φ` injective,
`Γ₁ ⧸ (Γ₁ ∩ gΓ₂g⁻¹)` and `φ(Γ₁) ⧸ (φ(Γ₁) ∩ φ(g)φ(Γ₂)φ(g)⁻¹)` are in bijection, by `φ` on
representatives.

This is index transport along an injective map, and nothing more: it identifies the two
decomposition quotients, leaving the acting group unchanged. `G` and `G'` are arbitrary groups
here, with no action in sight.

It does **not** supply a fundamental-domain tiling, and the reason is specific to the modular
setting rather than general: there the target acts on `ℍ` through a matrix group modulo scalars, so
an injective `φ` retains `-I ∈ Γ₂`, whose image is a non-identity element acting trivially — and
`MeasureTheory.IsFundamentalDomain` then holds for no set of positive measure, its disjointness
being `Pairwise` over distinct group elements. `decompQuotientEquivMapOfKerInfLe` is the version for
that application: it drops injectivity for a kernel condition, which is what leaves room for a
faithful action downstream. -/
noncomputable def decompQuotientEquivMapOfInjective {G' : Type*} [Group G'] (φ : G →* G')
    (hφ : Function.Injective φ) (Γ₁ Γ₂ : Subgroup G) (g : G) :
    DecompQuotient Γ₁ Γ₂ g ≃ DecompQuotient (Γ₁.map φ) (Γ₂.map φ) (φ g) :=
  TauCeti.QuotientGroup.congrOfMapEq (Subgroup.equivMapOfInjective Γ₁ φ hφ)
    (map_subgroupOf_smul φ hφ Γ₁ Γ₂ g)

@[simp]
theorem decompQuotientEquivMapOfInjective_mk {G' : Type*} [Group G'] (φ : G →* G')
    (hφ : Function.Injective φ) (Γ₁ Γ₂ : Subgroup G) (g : G) (y : Γ₁) :
    decompQuotientEquivMapOfInjective φ hφ Γ₁ Γ₂ g (QuotientGroup.mk y) =
      QuotientGroup.mk (Subgroup.equivMapOfInjective Γ₁ φ hφ y) := by
  unfold decompQuotientEquivMapOfInjective
  exact TauCeti.QuotientGroup.congrOfMapEq_mk _ _ _

/-- Equality of classes in `DecompQuotient H₁ H₂ g` gives the conjugation relation between their
representatives: `u₁⁻¹ u₂` lies in the stabilizer indexing the decomposition, so conjugating it
by `g` lands in `H₂`.

Note the two subgroups play different roles: the representatives live in `H₁`, which indexes the
quotient, while the conclusion lands in `H₂`, which is the one being conjugated. They coincide in
the common case `DecompQuotient H H g`. -/
-- Reach for this whenever a class equality `⟦u₁⟧ = ⟦u₂⟧` has to become a membership:
-- `QuotientGroup.eq` supplies the stabilizer membership and `conj_mem_of_stabilizer` does the
-- conjugation, so unfolding `QuotientGroup.leftRel` by hand duplicates both.
lemma conj_mem_of_mk_eq {H₁ H₂ : Subgroup G} (g : G) {u₁ u₂ : H₁}
    (h : (QuotientGroup.mk u₁ : DecompQuotient H₁ H₂ g) = QuotientGroup.mk u₂) :
    g⁻¹ * ((u₁ : G)⁻¹ * u₂) * g ∈ H₂ :=
  conj_mem_of_stabilizer g ⟨_, QuotientGroup.eq.mp h⟩

/-- **Shimura's decomposition of a double coset into right cosets.** `Γ₁gΓ₂` is the union of the
right cosets `Γ₁ · (g τᵥ⁻¹)`, where `τᵥ` runs over representatives of `Γ₂ ⧸ (Γ₂ ∩ g⁻¹Γ₁g)` — the
mirror of `DoubleCoset.doubleCoset_eq_iUnion_leftCosets`, and of Mathlib's
`doubleCoset_union_rightCoset`, which is indexed by all of `Γ₂` and so repeats each coset.

The inverse on `τᵥ` is what converts the *left*-coset quotient `Γ₂ ⧸ (Γ₂ ∩ g⁻¹Γ₁g)` into an index
for the right cosets: `Γ₁ g τ = Γ₁ g τ'` exactly when `τ'τ⁻¹ ∈ Γ₂ ∩ g⁻¹Γ₁g`.

It lives here rather than beside `doubleCoset_eq_iUnion_leftCosets` because it is phrased with
`DecompQuotient`, which this file defines. -/
lemma doubleCoset_eq_iUnion_rightCosets (Γ₁ Γ₂ : Subgroup G) (g : G) :
    doubleCoset g Γ₁ Γ₂ =
      ⋃ v : DecompQuotient Γ₂ Γ₁ g⁻¹,
        MulOpposite.op (g * ((v.out : G))⁻¹) • (Γ₁ : Set G) := by
  rw [← doubleCoset_union_rightCoset]
  refine le_antisymm (Set.iUnion_subset fun t ↦ ?_) (Set.iUnion_subset fun v ↦ ?_)
  · -- `t : Γ₂` lands in the coset of the class of `t⁻¹`
    refine Set.subset_iUnion_of_subset (QuotientGroup.mk t⁻¹) (le_of_eq ?_)
    refine (rightCoset_eq_iff Γ₁).mpr ?_
    have h := conj_mem_of_mk_eq (H₁ := Γ₂) (H₂ := Γ₁) g⁻¹ (Quotient.out_eq (QuotientGroup.mk t⁻¹))
    simpa [mul_assoc] using h
  · exact Set.subset_iUnion_of_subset ((v.out)⁻¹) (le_of_eq (by simp))

/-- **A right-coset decomposition criterion.** Suppose every product `a * g` with `g ∈ Γ₂`
factors as `d * rep i` with `d ∈ Γ₁`, and conversely every `rep i` equals `a * g` for some
`g ∈ Γ₂`. Then the double coset `Γ₁ a Γ₂` is the union of the right cosets
`Γ₁ · rep i`.

This criterion proves coverage only; injectivity of the representative family is a separate
property. -/
lemma doubleCoset_eq_iUnion_rightCosets_of_forall_exists {ι : Type*} (Γ₁ Γ₂ : Subgroup G)
    (a : G) (rep : ι → G)
    (hforward : ∀ g : G, g ∈ Γ₂ → ∃ (i : ι) (d : G), d ∈ Γ₁ ∧ a * g = d * rep i)
    (hreverse : ∀ i : ι, ∃ g : G, g ∈ Γ₂ ∧ a * g = rep i) :
    doubleCoset a Γ₁ Γ₂ = ⋃ i : ι, MulOpposite.op (rep i) • (Γ₁ : Set G) := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (Set.iUnion_subset fun i x hx ↦ ?_)
  · obtain ⟨g₁, hg₁, g₂, hg₂, rfl⟩ := mem_doubleCoset.mp hx
    obtain ⟨i, d, hd, heq⟩ := hforward g₂ hg₂
    refine Set.mem_iUnion.mpr ⟨i, (mem_rightCoset_iff _).mpr ?_⟩
    have hx' : g₁ * a * g₂ * (rep i)⁻¹ = g₁ * d := by
      rw [mul_assoc g₁, heq, mul_assoc, mul_inv_cancel_right]
    rw [hx']
    exact Γ₁.mul_mem hg₁ hd
  · obtain ⟨g, hg, hgeq⟩ := hreverse i
    refine mem_doubleCoset.mpr ⟨x * (rep i)⁻¹, (mem_rightCoset_iff _).mp hx,
      g, hg, ?_⟩
    rw [mul_assoc, hgeq, inv_mul_cancel_right]

/-- The right cosets of `doubleCoset_eq_iUnion_rightCosets` are pairwise distinct, so that union
is a partition and the sum of a `Γ₁`-invariant function over it counts each coset once. -/
lemma op_mul_out_inv_smul_injective (Γ₁ Γ₂ : Subgroup G) (g : G) :
    Function.Injective fun v : DecompQuotient Γ₂ Γ₁ g⁻¹ ↦
      MulOpposite.op (g * ((v.out : G))⁻¹) • (Γ₁ : Set G) := by
  intro v w hvw
  have h := (rightCoset_eq_iff Γ₁).mp hvw.symm
  rw [← QuotientGroup.out_eq' v, ← QuotientGroup.out_eq' w, QuotientGroup.eq,
    Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
    ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, inv_inv]
  simpa [mul_assoc] using h

/-! ### Representatives of the right cosets in a double-coset decomposition -/

variable {Δ : Submonoid G}

/-- The representative `δ τᵥ⁻¹` of the `v`-th right coset `Γ₁ aᵥ` in the decomposition
`Γ₁ δ Γ₂ = ⊔ᵥ Γ₁ aᵥ`, where `δ` is the chosen representative of the double coset `D` and `τᵥ`
runs over the chosen representatives of `Γ₂ ⧸ (Γ₂ ∩ δ⁻¹Γ₁δ)`.

This is the named form of the union in `doubleCoset_eq_iUnion_rightCosets` above, at `g := D.out`.
It is pure group theory — `δ τᵥ⁻¹` in any group — which is why it sits here rather than with the
modular-forms slash action that consumes it.

The inverse is what converts the *left*-coset quotient Mathlib supplies into the right-coset
index the decomposition needs. -/
noncomputable def rightCosetRep {Γ₁ Γ₂ : Subgroup G} (D : HeckeCoset Δ Γ₁ Γ₂)
    (v : DecompQuotient Γ₂ Γ₁ (D.out : G)⁻¹) : G :=
  (D.out : G) * (v.out : G)⁻¹

/-- Defining equation for `rightCosetRep`. Since `rightCosetRep` is not `@[expose]`, a
downstream module rewrites with this instead of unfolding the body. -/
lemma rightCosetRep_def {Γ₁ Γ₂ : Subgroup G} (D : HeckeCoset Δ Γ₁ Γ₂)
    (v : DecompQuotient Γ₂ Γ₁ (D.out : G)⁻¹) :
    rightCosetRep D v = (D.out : G) * (v.out : G)⁻¹ := (rfl)

/-- **Shimura's decomposition of the double coset**, in the `rightCosetRep` spelling:
`Γ₁ δ Γ₂ = ⋃ᵥ Γ₁ (δ τᵥ⁻¹)`. Since `rightCosetRep` is not `@[expose]`, this is how a downstream
module reads `DoubleCoset.doubleCoset_eq_iUnion_rightCosets` at the representatives the slash sum
is defined with. -/
lemma doubleCoset_eq_iUnion_rightCosetRep {Γ₁ Γ₂ : Subgroup G} (D : HeckeCoset Δ Γ₁ Γ₂) :
    doubleCoset (D.out : G) Γ₁ Γ₂ =
      ⋃ v, MulOpposite.op (rightCosetRep D v) • (Γ₁ : Set G) := by
  simpa only [rightCosetRep_def] using
    doubleCoset_eq_iUnion_rightCosets Γ₁ Γ₂ (D.out : G)

/-- **The pieces of that decomposition are pairwise distinct**, in the same spelling:
`DoubleCoset.op_mul_out_inv_smul_injective` read at `rightCosetRep`. -/
lemma op_rightCosetRep_smul_injective {Γ₁ Γ₂ : Subgroup G} (D : HeckeCoset Δ Γ₁ Γ₂) :
    Function.Injective fun v : DecompQuotient Γ₂ Γ₁ (D.out : G)⁻¹ ↦
      MulOpposite.op (rightCosetRep D v) • (Γ₁ : Set G) := by
  simpa only [rightCosetRep_def] using op_mul_out_inv_smul_injective Γ₁ Γ₂ (D.out : G)

/-- Each representative lies in the double coset, being a member of its own piece. -/
lemma rightCosetRep_mem_doubleCoset {Γ₁ Γ₂ : Subgroup G} (D : HeckeCoset Δ Γ₁ Γ₂)
    (v : DecompQuotient Γ₂ Γ₁ (D.out : G)⁻¹) :
    rightCosetRep D v ∈ doubleCoset (D.out : G) Γ₁ Γ₂ := by
  rw [doubleCoset_eq_iUnion_rightCosetRep D]
  exact Set.mem_iUnion_of_mem v (mem_own_rightCoset Γ₁.toSubmonoid _)

/-- Every member of the double coset shares its right coset with a chosen representative: it
lies in one of the pieces, and two right cosets of `Γ₁` that meet are equal. -/
lemma exists_rightCosetRep_smul_eq {Γ₁ Γ₂ : Subgroup G} (D : HeckeCoset Δ Γ₁ Γ₂) {x : G}
    (hx : x ∈ doubleCoset (D.out : G) Γ₁ Γ₂) :
    ∃ v : DecompQuotient Γ₂ Γ₁ (D.out : G)⁻¹,
      MulOpposite.op x • (Γ₁ : Set G) =
        MulOpposite.op (rightCosetRep D v) • (Γ₁ : Set G) := by
  rw [doubleCoset_eq_iUnion_rightCosetRep D] at hx
  obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hx
  exact ⟨v, (rightCoset_eq_iff Γ₁).mpr (by simpa using inv_mem ((mem_rightCoset_iff _).mp hv))⟩

/-- **Two families of representatives of the same right cosets are matched by a bijection.**
If the cosets `Γ₁ aᵢ` are pairwise distinct and cover `Γ₁ D.out Γ₂`, then the index type `ι` is
matched with `DecompQuotient Γ₂ Γ₁ (D.out)⁻¹` — the index Shimura's decomposition sums over — by a
bijection `φ` carrying each `Γ₁ aᵢ` to `Γ₁ (rightCosetRep D (φ i))`.

This is pure coset bookkeeping. It identifies the two index sets compatibly with the cosets they
name, and only that: the matched representatives `aᵢ` and `rightCosetRep D (φ i)` differ by a
factor of `Γ₁`, so a summand that can see the representative still distinguishes them. Equating
two sums over the families needs, in addition, a summand depending only on the coset — for a
slash term, `SlashAction.slash_eq_of_rightCoset_eq` on a `Γ₁`-invariant function; for a
representation, `Representation.comp_eq_of_rightCoset_eq`. -/
theorem exists_bijective_rightCosetRep_smul_eq {Γ₁ Γ₂ : Subgroup G} (D : HeckeCoset Δ Γ₁ Γ₂)
    {ι : Type*} (a : ι → G)
    (hcover : doubleCoset (D.out : G) Γ₁ Γ₂ = ⋃ i, MulOpposite.op (a i) • (Γ₁ : Set G))
    (hinj : Function.Injective fun i ↦ MulOpposite.op (a i) • (Γ₁ : Set G)) :
    ∃ φ : ι → DecompQuotient Γ₂ Γ₁ (D.out : G)⁻¹, Function.Bijective φ ∧
      ∀ i, MulOpposite.op (a i) • (Γ₁ : Set G) =
        MulOpposite.op (rightCosetRep D (φ i)) • (Γ₁ : Set G) := by
  classical
  -- Mathlib's own lemma; stated for a submonoid, so `Γ₁` is passed through `toSubmonoid`.
  have hself : ∀ x : G, x ∈ MulOpposite.op x • (Γ₁ : Set G) := fun x ↦
    mem_own_rightCoset Γ₁.toSubmonoid x
  -- Each family's cosets occur in the other: every `aᵢ` lies in the double coset, and every
  -- chosen representative lies in some `Γ₁ aᵢ`, two right cosets that meet being equal.
  choose φ hφ using fun i ↦ exists_rightCosetRep_smul_eq D
    (hcover ▸ Set.mem_iUnion_of_mem i (hself (a i)))
  have key' : ∀ v, ∃ i, MulOpposite.op (rightCosetRep D v) • (Γ₁ : Set G) =
      MulOpposite.op (a i) • (Γ₁ : Set G) := by
    intro v
    have hmem := rightCosetRep_mem_doubleCoset D v
    rw [hcover] at hmem
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
    exact ⟨i, (rightCoset_eq_iff Γ₁).mpr (by simpa using inv_mem ((mem_rightCoset_iff _).mp hi))⟩
  -- Indices with the same image under `φ` name the same coset of the family `(aᵢ)`, which `hinj`
  -- then identifies; stated separately so that `hinj` is applied to this equality itself.
  have hcoset : ∀ i j, φ i = φ j → MulOpposite.op (a i) • (Γ₁ : Set G) =
      MulOpposite.op (a j) • (Γ₁ : Set G) := fun i j hij ↦ by
    rw [hφ i, hφ j, hij]
  refine ⟨φ, ⟨fun i j hij ↦ hinj (hcoset i j hij), fun v ↦ ?_⟩, hφ⟩
  obtain ⟨i, hi⟩ := key' v
  exact ⟨i, (op_rightCosetRep_smul_injective D (hi.trans (hφ i))).symm⟩

/-- **Each fibre of the naming map has `m` elements.** Let `g` name, for each index `i`, the
right coset that `aᵢ` lies in — `Γ₁ aᵢ = Γ₁ (rightCosetRep D (g i))` — and let every right coset
of the double coset be named by exactly `m` members of the family. Then `g i = v` for exactly
`m` indices `i`, whatever `v`.

The hypothesis counts indices by the coset they name and the conclusion counts them by their
image under `g`; the two agree because `rightCosetRep` names distinct cosets by distinct
elements (`op_rightCosetRep_smul_injective`).

Like `exists_bijective_rightCosetRep_smul_eq` this is pure coset bookkeeping. It is the counting
half of the multiplicity-weighted collapse of a sum over a family that names each right coset `m`
times: each fibre has `m` elements. Reaching `m •` a single operator needs the other half too —
that the terms on a fibre agree, which is what a summand depending only on the right coset
supplies. -/
theorem card_filter_eq_of_rightCosetRep_smul_eq {Γ₁ Γ₂ : Subgroup G} (D : HeckeCoset Δ Γ₁ Γ₂)
    {ι : Type*} [Fintype ι] {a : ι → G} {m : ℕ}
    (hcard : ∀ x ∈ doubleCoset (D.out : G) Γ₁ Γ₂,
      Nat.card {i // MulOpposite.op (a i) • (Γ₁ : Set G) = MulOpposite.op x • (Γ₁ : Set G)} = m)
    {g : ι → DecompQuotient Γ₂ Γ₁ (D.out : G)⁻¹}
    (hg : ∀ i, MulOpposite.op (a i) • (Γ₁ : Set G) =
      MulOpposite.op (rightCosetRep D (g i)) • (Γ₁ : Set G))
    (v : DecompQuotient Γ₂ Γ₁ (D.out : G)⁻¹) [DecidablePred fun i ↦ g i = v] :
    (Finset.univ.filter fun i ↦ g i = v).card = m := by
  classical
  have hfib : (Finset.univ.filter fun i ↦ g i = v) =
      Finset.univ.filter fun i ↦ MulOpposite.op (a i) • (Γ₁ : Set G) =
        MulOpposite.op (rightCosetRep D v) • (Γ₁ : Set G) :=
    Finset.filter_congr fun i _ ↦
      ⟨fun h ↦ h ▸ hg i, fun h ↦ op_rightCosetRep_smul_injective D ((hg i).symm.trans h)⟩
  have hm := hcard _ (rightCosetRep_mem_doubleCoset D v)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hm
  rw [hfib, hm]

end DoubleCoset

namespace IsHeckeTriple

/-- Every member of the double coset `H₁gH₂` of an element of `Δ` lies in `Δ`. -/
theorem mem_of_mem_doubleCoset {Δ : Submonoid G} {H₁ H₂ : Subgroup G} [IsHeckeTriple Δ H₁ H₂]
    {g x : G} (hg : g ∈ Δ) (hx : x ∈ doubleCoset g (H₁ : Set G) H₂) : x ∈ Δ := by
  obtain ⟨h₁, hh₁, h₂, hh₂, rfl⟩ := mem_doubleCoset.mp hx
  exact mul_mem (mul_mem (mem_of_mem_left H₂ hh₁) hg) (mem_of_mem_right H₁ hh₂)

/-- For a Hecke triple, the decomposition quotient of any `g : Δ` is finite: `Δ`
commensurates `H₂`, which is commensurable with `H₁`. -/
noncomputable instance {Δ : Submonoid G} {H₁ H₂ : Subgroup G} [IsHeckeTriple Δ H₁ H₂]
    (g : Δ) : Fintype (DecompQuotient H₁ H₂ (g : G)) :=
  Subgroup.fintypeOfIndexNeZero
    (IsHeckeTriple.commensurable_conjAct_right g).1.relIndex_ne_zero

/-- Conjugating the *left* subgroup by the inverse of an element of `Δ` gives a subgroup
commensurable with the right one. This is `commensurable_conjAct_right` on the other flank:
the commensurator is a subgroup, so it contains `g⁻¹` along with `g`.

It is what makes `DecompQuotient H₂ H₁ g⁻¹` — the index of Shimura's decomposition of `H₁gH₂`
into *right* cosets `H₁a` — finite. -/
theorem commensurable_conjAct_inv_left {Δ : Submonoid G} {H₁ H₂ : Subgroup G}
    [IsHeckeTriple Δ H₁ H₂] (g : Δ) :
    Commensurable (ConjAct.toConjAct (g : G)⁻¹ • H₁) H₂ := by
  have hg : Commensurable (ConjAct.toConjAct ((g : G)⁻¹) • H₁) H₁ :=
    inv_mem (mem_commensurator_left H₂ g)
  exact hg.trans (commensurable (Δ := Δ))

/-- For a Hecke triple, the *right*-coset decomposition quotient of any `g : Δ` is finite.

This is the companion of the instance above on the other flank, and it is the finiteness the
slash sum over Shimura's decomposition `H₁gH₂ = ⊔ᵥ H₁aᵥ` needs. `Finite` rather than `Fintype`:
no enumeration is chosen here, and a second `Fintype` on a quotient of the same shape would
compete with the one above. -/
instance {Δ : Submonoid G} {H₁ H₂ : Subgroup G} [IsHeckeTriple Δ H₁ H₂] (g : Δ) :
    Finite (DecompQuotient H₂ H₁ (g : G)⁻¹) :=
  @Finite.of_fintype _
    (Subgroup.fintypeOfIndexNeZero
      (IsHeckeTriple.commensurable_conjAct_inv_left g).1.relIndex_ne_zero)

end IsHeckeTriple

namespace HeckeCoset

variable {G : Type*} [Group G] {Δ : Submonoid G} {H₁ H₂ : Subgroup G}

variable [IsHeckeTriple Δ H₁ H₂]

end HeckeCoset

namespace HeckeCosetModule

variable {G : Type*} [Group G] {Δ : Submonoid G} {H₁ H₂ : Subgroup G}

section SingleWrapper

variable (R : Type*) [Zero R]

/-- A basis element of the Hecke coset module: `single R D b` is the formal sum `b • [D]`. As
for `Finsupp` itself, this is the type-correct way to produce elements of
`HeckeCosetModule Δ H₁ H₂ R`. Only `[Zero R]` is assumed, so consumers with coefficient
assumptions below `Semiring` (the left-coset scalar operations) can use it. -/
noncomputable def single (D : HeckeCoset Δ H₁ H₂) (b : R) :
    HeckeCosetModule Δ H₁ H₂ R :=
  Finsupp.single D b

/-- `Finsupp.sum_single_index`, as a wrapper-level equation: summing over a basis element
evaluates the summand at its point. -/
lemma sum_single_index {N : Type*} [AddCommMonoid N] {D : HeckeCoset Δ H₁ H₂} {b : R}
    {F : HeckeCoset Δ H₁ H₂ → R → N} (h : F D 0 = 0) : (single R D b).sum F = F D b :=
  Finsupp.sum_single_index h

/-- Evaluating a basis element: `single R D b` is `b` at `D` and `0` elsewhere. -/
@[simp, grind =]
lemma single_apply {D A : HeckeCoset Δ H₁ H₂} {b : R} [Decidable (D = A)] :
    single R D b A = if D = A then b else 0 :=
  Finsupp.single_apply

end SingleWrapper

section SingleAlgebra

variable (R : Type*) [AddCommMonoid R]

/-- `Finsupp.single_zero`, as a wrapper-level equation. -/
@[simp] lemma single_zero (D : HeckeCoset Δ H₁ H₂) : single R D (0 : R) = 0 :=
  Finsupp.single_zero D

/-- Every element is the sum of its basis components. -/
@[simp]
lemma sum_single (f : HeckeCosetModule Δ H₁ H₂ R) : f.sum (single R) = f :=
  Finsupp.sum_single f

/-- `Finsupp.single_add`, as a wrapper-level equation. -/
@[simp]
lemma single_add (D : HeckeCoset Δ H₁ H₂) (b c : R) :
    single R D (b + c) = single R D b + single R D c :=
  Finsupp.single_add D b c

/-- `Finsupp.induction_linear`, restated for the wrapper type `HeckeCosetModule Δ H₁ H₂ R` in
its basis vocabulary `single`, in the same way that `MonoidAlgebra.induction_linear` restates
it for `MonoidAlgebra`: to prove a property of all elements, prove it for `0`, for sums, and
for basis elements. -/
lemma induction_linear {p : HeckeCosetModule Δ H₁ H₂ R → Prop}
    (f : HeckeCosetModule Δ H₁ H₂ R) (h0 : p 0)
    (hadd : ∀ f g : HeckeCosetModule Δ H₁ H₂ R, p f → p g → p (f + g))
    (hsingle : ∀ (D : HeckeCoset Δ H₁ H₂) (b : R), p (single R D b)) : p f :=
  Finsupp.induction_linear f h0 hadd hsingle

end SingleAlgebra

section SingleModule

variable (R : Type*) [Semiring R]

/-- The `R`-module structure of the Hecke coset module, transporting the standard `Finsupp`
module structure to the wrapper type. -/
noncomputable instance instModule : Module R (HeckeCosetModule Δ H₁ H₂ R) :=
  inferInstanceAs (Module R (HeckeCoset Δ H₁ H₂ →₀ R))

/-- Scaling the unit basis element produces the basis element of the scalar. -/
@[simp]
lemma smul_single_one (D : HeckeCoset Δ H₁ H₂) (b : R) : b • single R D 1 = single R D b :=
  Finsupp.smul_single_one D b

end SingleModule

/-! ### Pointwise evaluation

`HeckeCosetModule` is a `def` over `Finsupp`, so Mathlib's `Finsupp` evaluation lemmas hold
definitionally but neither `rw` nor `simp` can match them through the wrapper. These are the
wrapper-level restatements; without them every consumer re-derives its own private copies.
Each is stated at the coefficient assumptions its underlying operation actually needs: the
`FunLike` coercion and `Finsupp.support` need only `[Zero R]`, while the wrapper's `0`, `+`
and `•` come from its `AddCommMonoid` and `Module` instances. -/

section EvalSupport

variable {R : Type*} [Zero R]

/-- `Finsupp.mem_support_iff`, at the wrapper type. -/
@[simp, grind =] lemma mem_support_iff {f : HeckeCosetModule Δ H₁ H₂ R}
    {D : HeckeCoset Δ H₁ H₂} : D ∈ f.support ↔ f D ≠ 0 :=
  Finsupp.mem_support_iff

/-- `Finsupp.notMem_support_iff`, at the wrapper type: the elimination form of
`mem_support_iff`. Deliberately unannotated — `mem_support_iff` is the `@[simp]` normal form,
and `simp` discharges this direction from it. -/
lemma notMem_support_iff {f : HeckeCosetModule Δ H₁ H₂ R} {D : HeckeCoset Δ H₁ H₂} :
    D ∉ f.support ↔ f D = 0 :=
  Finsupp.notMem_support_iff

/-- `Finsupp.sum` unfolded to a `Finset.sum`, at the wrapper type. -/
-- `rfl` rather than a cited lemma: `Finsupp.sum` is a plain `def` for exactly this
-- `Finset.sum`, and Mathlib exposes no unfolding lemma to name here.
lemma sum_def {N : Type*} [AddCommMonoid N] (f : HeckeCosetModule Δ H₁ H₂ R)
    (F : HeckeCoset Δ H₁ H₂ → R → N) : f.sum F = ∑ D ∈ f.support, F D (f D) := (rfl)

/-- `Finsupp.sum_apply`, at the wrapper type: evaluation commutes with a `Finsupp.sum`. The
target coefficients are independent of the source's. -/
@[simp, grind =] lemma sum_apply {S : Type*} [AddCommMonoid S] {H₃ H₄ : Subgroup G}
    (f : HeckeCosetModule Δ H₁ H₂ R)
    (F : HeckeCoset Δ H₁ H₂ → R → HeckeCosetModule Δ H₃ H₄ S) (D : HeckeCoset Δ H₃ H₄) :
    (f.sum F) D = f.sum fun E c ↦ F E c D :=
  Finsupp.sum_apply

end EvalSupport

section EvalZero

variable {R : Type*} [AddCommMonoid R]

/-- `Finsupp.zero_apply`, at the wrapper type. Not `@[grind =]`: unlike Mathlib's
`Finsupp.zero_apply`, where `M` is recoverable from `(0 : α →₀ M)`, the wrapper's coercion
leaves `R` and its `AddCommMonoid` uninstantiable, and `grind` rejects the pattern. -/
@[simp] lemma zero_apply (D : HeckeCoset Δ H₁ H₂) :
    (0 : HeckeCosetModule Δ H₁ H₂ R) D = 0 :=
  Finsupp.zero_apply

end EvalZero

section EvalSMul

variable {R : Type*} [Semiring R]

/-- `Finsupp.smul_apply`, at the wrapper type. -/
@[simp, grind =] lemma smul_apply (a : R) (f : HeckeCosetModule Δ H₁ H₂ R)
    (D : HeckeCoset Δ H₁ H₂) : (a • f) D = a * f D :=
  (Finsupp.smul_apply a f D).trans (smul_eq_mul _ _)

/-- `Finsupp.sum_smul_index`, at the wrapper type: a scalar pushes into a `Finsupp.sum`. -/
@[grind =] lemma sum_smul_index {N : Type*} [AddCommMonoid N] (a : R)
    (f : HeckeCosetModule Δ H₁ H₂ R) (F : HeckeCoset Δ H₁ H₂ → R → N) (h0 : ∀ D, F D 0 = 0) :
    (a • f).sum F = f.sum fun D c ↦ F D (a * c) :=
  Finsupp.sum_smul_index h0

end EvalSMul

end HeckeCosetModule
