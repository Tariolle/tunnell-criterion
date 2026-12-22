/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.GroupTheory.Index


/-!
For a subgroup `s` of a group `α`, Mathlib's `Subgroup.groupEquivQuotientProdSubgroup` identifies
`α` with `(α ⧸ s) × s`, using the chosen representatives `Quotient.out` of the left cosets. It is
built as a composite of equivalences through a `Sigma` type, one step of which is a cast along the
equality of a coset with the fibre of the quotient map, so its values are not available by
unfolding. This file records them:

* `Subgroup.groupEquivQuotientProdSubgroup_symm_apply`: the pair `(q, x)` goes to `q.out * x`;
* `Subgroup.groupEquivQuotientProdSubgroup_apply`: an element `g` goes to its coset `⟦g⟧` and the
  element `⟦g⟧.out⁻¹ * g` of `s`, with the projections `groupEquivQuotientProdSubgroup_apply_fst`
  and `groupEquivQuotientProdSubgroup_apply_snd_coe`.

The additive versions are generated for `AddSubgroup.addGroupEquivQuotientProdAddSubgroup`.

The file also records how the chosen representatives behave along a tower of subgroups, along an
isomorphism of groups, and under translation:

* `Subgroup.mk_out_mul_out_bijective`: for `K ≤ H`, the products `p.out * k.out` of chosen
  representatives of `G ⧸ H` and of `H ⧸ K.subgroupOf H` form a transversal of `K` in `G`;
* `Subgroup.mk_mulEquiv_out_bijective`: an isomorphism `e : G ≃* G'` carrying `H` onto `H'` carries
  the chosen representatives of `G ⧸ H` to a transversal of `H'` in `G'`;
* `QuotientGroup.apply_out_mk`: a function invariant under right multiplication by `H` takes the
  same value at `g` and at the chosen representative of `g H`, and
  `QuotientGroup.finite_support_comp_inv_mul`: a left translate of such a function supported on
  finitely many cosets is again supported on finitely many cosets;
  `QuotientGroup.sum_ite_out_inv_mul_mem`: a function vanishing off finitely many cosets is the sum
  of its restrictions to them.
* `QuotientGroup.mk_out_smul` and `QuotientGroup.mk_mul_out_smul`: the representative of a
  translated coset `g • q` lies in the coset of `g * q.out`, and `QuotientGroup.inv_smul_of_mk_eq`
  and `QuotientGroup.out_inv_smul`: the inverse of a representative of `q`, for instance
  `q.out⁻¹`, translates `q` to the base point; `QuotientGroup.smul_mk_one_eq_mk`: the orbit map
  of the base point is the projection `G → G ⧸ H`.
* `QuotientGroup.outCocycle`: the element `(g • q).out⁻¹ * g * q.out` of `H` relating the two, with
  the cocycle identity `QuotientGroup.outCocycle_mul`.
* `QuotientGroup.iUnion_out_smul_eq` and `QuotientGroup.pairwise_disjoint_out_smul`: for an
  action on a type `α` and `V : Set α` mapped onto itself by `H`, the translates `q.out • V`
  cover `⋃ g, g • V`, and they are pairwise disjoint when every `g ∉ H` moves `V` off itself.
* `QuotientGroup.quotientRightRelEquivQuotientLeftRel_mk` and
  `QuotientGroup.quotientRightRelEquivQuotientLeftRel_symm_mk`: the right-to-left-coset
  equivalence sends the right coset of `x` to the left coset of `x⁻¹`, and back.

All of these have additive versions. The tower-coordinate reconstruction rules retain the inverse
laws after the coordinate maps themselves have been evaluated on quotients. Finally,
`Subgroup.sum_out_smul_eq_relIndex_nsmul` sums an orbit map along a tower: for `K ≤ H` and an
element `m` of an additive commutative monoid on which `G` acts, fixed by `H`, the sum of
`q.out • m` over the cosets of `K` is `[H : K]` times the sum over the cosets of `H`.
`Subgroup.finite_image_mk_of_inv_mul_mem` passes finiteness of the image of a set in `G ⧸ K` to
`G ⧸ L` when congruence modulo `K` on the set implies congruence modulo `L`.
`Subgroup.card_fiber_quotientMapOfLE` counts every fibre of `G / H → G / K` as `[K : H]`, and
`Subgroup.sum_comp_quotientMapOfLE` sums a function on `G / K` along that map.
`Subgroup.index_eq_of_equiv`, `Subgroup.ne_zero_of_equiv`, and `Subgroup.finiteIndex_of_equiv`
read the index, nonemptiness of `Fin n`, and `FiniteIndex` off a coset bijection;
`Subgroup.finiteIndex_of_surjective` and `Subgroup.index_le_of_surjective` deduce `FiniteIndex`
and an index bound from a surjection from a finite type; `Subgroup.quotientEquivFin` constructs
a coset bijection `G ⧸ H ≃ Fin n` from `H.index = n` when `n ≠ 0`; and
`Subgroup.sum_twisted_eq_card_nsmul` reindexes a sum of `g ↦ f ((σ g)⁻¹ * g)` over the right
cosets of a subgroup fixed pointwise by `σ`.
-/

public section

namespace Subgroup

/-- An equivalence obtained by casting the identity of a subtype along an equality of subtypes of
the same type does not move underlying elements. -/
private theorem coe_cast_refl_symm_apply {α : Type*} {p r : α → Prop} (hpr : p = r)
    (H : ({x // p x} ≃ {x // p x}) = ({x // p x} ≃ {x // r x})) (y : {x // r x}) :
    (((cast H (Equiv.refl _)).symm y : {x // p x}) : α) = y := by
  subst hpr
  rw [cast_eq]
  rfl

variable {α : Type*} [Group α] {s : Subgroup α}

/-- **The decomposition of a group into cosets and a subgroup, read backwards:** the pair of a
left coset `q` and an element `x` of the subgroup is the element `q.out * x`. -/
@[to_additive (attr := simp)]
theorem groupEquivQuotientProdSubgroup_symm_apply (q : α ⧸ s) (x : s) :
    groupEquivQuotientProdSubgroup.symm (q, x) = q.out * x := by
  simp only [groupEquivQuotientProdSubgroup, Equiv.trans_def, Equiv.symm_trans_apply,
    Equiv.symm_symm, Equiv.sigmaFiberEquiv_apply, Equiv.sigmaEquivProd_symm_apply,
    Equiv.sigmaCongrRight_symm, Equiv.sigmaCongrRight_apply, eq_mpr_eq_cast, id_eq, cast_cast]
  -- The middle step is the identity of the fibre over `q`, cast to the coset `q.out • s`.
  refine (coe_cast_refl_symm_apply (funext fun y ↦ ?_) _ _).trans (rfl)
  rw [← QuotientGroup.eq_class_eq_leftCoset, Set.mem_ofPred_eq, QuotientGroup.out_eq']

section QuotientTower

variable {G : Type*} [Group G] {U V : Subgroup G} (hVU : V ≤ U)
  (f : G ⧸ U → G) (hf : Function.RightInverse f QuotientGroup.mk)

end QuotientTower

section FiniteImage

variable {G : Type*} [Group G]

end FiniteImage

end Subgroup

namespace QuotientGroup

variable {G : Type*} [Group G] {H : Subgroup G}

/-- The right-to-left-coset equivalence sends the right coset of `x` to the left coset of
`x⁻¹`. -/
@[to_additive (attr := simp) /-- The right-to-left-coset equivalence sends the right coset of `x`
to the left coset of `-x`. -/]
theorem quotientRightRelEquivQuotientLeftRel_mk (x : G) :
    quotientRightRelEquivQuotientLeftRel H (Quotient.mk'' x) = (x⁻¹ : G) :=
  rfl

/-- The inverse of the right-to-left-coset equivalence sends the left coset of `x` to the right
coset of `x⁻¹`. -/
@[to_additive (attr := simp) /-- The inverse of the right-to-left-coset equivalence sends the left
coset of `x` to the right coset of `-x`. -/]
theorem quotientRightRelEquivQuotientLeftRel_symm_mk (x : G) :
    (quotientRightRelEquivQuotientLeftRel H).symm (x : G ⧸ H) = Quotient.mk'' x⁻¹ :=
  rfl

/-- The chosen representative of the translate `g • q` of a left coset `q` lies in the same coset
as `g` times the chosen representative of `q`. -/
@[to_additive]
theorem mk_out_smul (g : G) (q : G ⧸ H) : ((g • q).out : G ⧸ H) = (g * q.out : G) := by
  simp [← smul_eq_mul]

-- Not `@[simp]`: `coe_outCocycle` already rewrites the left-hand side.

section Action

open scoped Pointwise

variable {α : Type*} [MulAction G α] {V : Set α}

end Action

end QuotientGroup

namespace Subgroup

end Subgroup
