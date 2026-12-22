/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Extension
public import TauCeti.FieldTheory.Galois.Quotient
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.FieldTheory.Galois.FixedField
public import Backport.Patch.Mathlib.Algebra.Order.Group.Cyclic
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Backport.Patch.Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Endomorphism
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Backport.Patch.Mathlib.Data.Nat.Squarefree
public import Backport.Patch.Mathlib.RingTheory.FractionalIdeal.Basic
public import Backport.Patch.Mathlib.RingTheory.Int.Basic
public import Backport.Patch.Mathlib.RingTheory.Localization.NumDen
public import Backport.Patch.Mathlib.RingTheory.Trace.Basic
public import Backport.Patch.Mathlib.RingTheory.Valuation.ValuativeRel.Basic


/-!
Let `L/K` be a finite separable extension and `σ : L →ₐ[K] Kˢ` a `K`-embedding of `L` into a
separable closure `Kˢ` of `K`. The automorphisms of `Kˢ` that fix `σ(L)` pointwise form an open
subgroup

```text
galoisSubgroup K L σ ≤ G_K = AbsoluteGaloisGroup K
```

of index `[L : K]`, and it is the absolute Galois group of `L`: the isomorphism of topological
groups `absoluteGaloisGroupEquivFixingSubgroup K L σ : G_L ≃ₜ* σ.fieldRange.fixingSubgroup` of
`TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Extension`, read at the open subgroup, is an
isomorphism `G_L ≃ₜ* galoisSubgroup K L σ` for the Krull topologies, which is what continuous
cohomology depends on.

The embedding is genuine data. Without one there is no homomorphism `G_L → G_K` induced by the
extension `L/K`, hence no realization of `G_L` as a subgroup of `G_K`, and two embeddings cut out
conjugate subgroups. Restriction, corestriction and the other subgroup-indexed operations of
Galois cohomology along `L/K` are the operations at `galoisSubgroup K L σ`, read through
`galoisSubgroupEquiv K L σ`, and their independence of `σ` is a statement about those operations
rather than about the subgroup. The index formula is what discharges the finite-index and
index-two hypotheses those operations carry.

Finiteness of `L/K` enters in three places: it makes the fixing subgroup open, so that it can be
packaged as the `OpenSubgroup` `galoisSubgroup K L σ`; it is the hypothesis of the finite-degree
index formula `galoisSubgroup_index`; and, through the packaging, it is carried by
`galoisSubgroupEquiv K L σ` and its application lemmas. The identification of separable closures
and the isomorphism of Galois groups themselves need no finiteness and live in the imported
module. Separability of `L/K` is a consequence of the existence of `σ` and is not assumed.

When `L/K` is normal, every automorphism of `Kˢ` preserves `σ(L)`, so restriction
`σ.restrictNormalHom : G_K →* Gal(L/K)` along `σ` is defined; it is surjective with kernel the
subgroup fixing `σ(L)`, and `quotientFixingSubgroupFieldRangeEquiv K L σ` is the induced
isomorphism `G_K ⧸ Gal(Kˢ/σ(L)) ≃* Gal(L/K)`. This part uses normality but not finiteness. When
`L/K` is both finite and normal, the subgroup fixing `σ(L)` is packaged as the open normal subgroup
`galoisOpenNormalSubgroup K L σ`, the level of `L` among the finite quotients of `G_K`. When
`L/K` is finite Galois, all embeddings have the same image, the normal closure of `L` in `Kˢ`, and
`fixingOpenNormalSubgroup K L` is this subgroup with no embedding chosen.

* `TauCeti.galoisSubgroup K L σ`: the open subgroup of `G_K` fixing `σ(L)` pointwise, for a
  finite `L/K`.
* `TauCeti.galoisSubgroupEquiv K L σ`: the isomorphism of topological groups
  `G_L ≃ₜ* galoisSubgroup K L σ`.
* `TauCeti.quotientFixingSubgroupFieldRangeEquiv K L σ`: for a normal `L/K`, the isomorphism
  `G_K ⧸ Gal(Kˢ/σ(L)) ≃* Gal(L/K)` induced by restriction `σ.restrictNormalHom`.
* `TauCeti.galoisOpenNormalSubgroup K L σ`: for a finite normal `L/K`, the subgroup fixing
  `σ(L)` as an open normal subgroup of `G_K`; for such `L/K`, `galoisSubgroup K L σ` is normal
  (`TauCeti.normal_galoisSubgroup`).
* `TauCeti.quotientGaloisSubgroupEquiv K L σ`: for a finite normal `L/K`, the isomorphism of
  topological groups `G_K ⧸ galoisSubgroup K L σ ≃ₜ* Gal(L/K)`.
* `TauCeti.fixingOpenNormalSubgroup K L`: for a finite `L/K`, the open normal subgroup of `G_K`
  fixing the normal closure of `L` in `Kˢ`, with no embedding chosen.
* `TauCeti.absoluteGaloisGroupExtend K L σ`: the injective continuous homomorphism
  `Field.absoluteGaloisGroup L →* Field.absoluteGaloisGroup K` between Mathlib's absolute Galois
  groups, `galoisSubgroupEquiv K L σ` followed by the inclusion of `galoisSubgroup K L σ`;
  `TauCeti.continuousAbsoluteGaloisGroupExtend K L σ` bundles it as `G_L →ₜ* G_K`.
* `TauCeti.absoluteGaloisGroupExtendEquiv K L σ hU`: for a subgroup `U` of
  `Field.absoluteGaloisGroup K` that is the image of `absoluteGaloisGroupExtend K L σ`, the
  isomorphism of topological groups `Field.absoluteGaloisGroup L ≃ₜ* U`.
* `TauCeti.absoluteGaloisGroupRestrictSubgroupEquiv K L σ hU`: for such a `U`, the restriction
  isomorphism `U ≃ₜ* Gal(Kˢ/σ(L))` onto the subgroup of Tau Ceti's `G_K` fixing `σ(L)`.
* `TauCeti.absoluteGaloisGroupExtendQuotientEquiv K L σ hU`: for such a `U` and a finite normal
  `L/K`, the isomorphism `Field.absoluteGaloisGroup K ⧸ U ≃* Gal(L/K)`.

* `TauCeti.exists_le_hasEnoughRootsOfUnity`: below every open subgroup, there is an open subgroup
  whose fixed field contains the `p`-th roots of unity when `p` is nonzero in the base field.

* `TauCeti.mem_galoisSubgroup_iff_apply_eq_of_adjoin_eq_top`,
  `TauCeti.mem_galoisSubgroup_iff_apply_eq_of_finrank_eq_two`: when `x` generates `L`, for instance
  any `x ∉ K` in a quadratic `L`, membership in `galoisSubgroup K L σ` is fixing `σ x`.
* `TauCeti.galoisSubgroup_index`: the index of `galoisSubgroup K L σ` in `G_K` is `[L : K]`, so
  the subgroup fixing `σ(L)` has finite index
  (`TauCeti.finiteIndex_fixingSubgroup_fieldRange`, `TauCeti.finiteIndex_galoisSubgroup`).
* `TauCeti.galoisSubgroupEquiv_apply_separableClosureRingEquiv`: the isomorphism intertwines the
  actions of `G_L` on `Lˢ` and of `G_K` on `Kˢ` through `separableClosureRingEquiv K L σ`.
* `TauCeti.absoluteGaloisGroupExtend_apply_separableClosureRingEquiv`: the embedding of Mathlib's
  absolute Galois groups intertwines the actions on the identified separable closures.
* `TauCeti.mem_range_absoluteGaloisGroupExtend_iff`,
  `TauCeti.isOpen_range_absoluteGaloisGroupExtend`,
  `TauCeti.index_range_absoluteGaloisGroupExtend`: the image of `G_L` in Mathlib's `G_K` is the
  open subgroup `galoisSubgroup K L σ`, of index `[L : K]`; its image under the restriction
  isomorphism is the subgroup fixing `σ(L)` (`TauCeti.map_range_absoluteGaloisGroupExtend`).
* `TauCeti.quotientFixingSubgroupFieldRangeEquiv_mk`,
  `TauCeti.quotientGaloisSubgroupEquiv_mk`,
  `TauCeti.absoluteGaloisGroupExtendQuotientEquiv_mk`: the three quotient isomorphisms send the
  class of `g` to its restriction along `σ`.
* `TauCeti.toSubgroup_eq_fixingSubgroup_of_fixedField_eq`: an open subgroup of `G_K` is the
  subgroup fixing its fixed field, which is finite over `K`
  (`TauCeti.finiteDimensional_fixedField_toSubgroup`); `TauCeti.fixedField_toSubgroup_top`: the
  fixed field of `G_K` is `K`.
* `TauCeti.prod_restrictNormal_out`: if the fixed field `E` of an open subgroup `U` is normal over
  `K`, then a product over `G_K ⧸ U` of a function of the restricted coset representatives is the
  product over `Gal(E/K)`.
* `TauCeti.exists_galoisOpenNormalSubgroup_eq`: every open normal subgroup of `G_K` is
  `galoisOpenNormalSubgroup K E E.val` for a finite Galois intermediate field `E` of `Kˢ/K`.
* `TauCeti.fixingOpenNormalSubgroup_eq_galoisOpenNormalSubgroup`: for a finite Galois `L/K`,
  `fixingOpenNormalSubgroup K L` is `galoisOpenNormalSubgroup K L σ` for every embedding `σ`.

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Ch. I §5 for
  restriction and corestriction along a finite extension, and Ch. VI §1 for the absolute Galois
  group at the separable closure.
-/

public section

noncomputable section

namespace TauCeti

open IntermediateField

variable (K : Type*) [Field K] (L : Type*) [Field L] [Algebra K L]
  (σ : L →ₐ[K] SeparableClosure K) [FiniteDimensional K L]

/-! ### The open subgroup -/

/-- **The open subgroup of `G_K` cut out by a `K`-embedding of `L` into `Kˢ`**: the automorphisms
of `Kˢ` fixing `σ(L)` pointwise. It is open because `L/K` is finite, and `galoisSubgroupEquiv`
identifies it with the absolute Galois group of `L`. -/
def galoisSubgroup : OpenSubgroup (AbsoluteGaloisGroup K) where
  toSubgroup := σ.fieldRange.fixingSubgroup
  isOpen' :=
    haveI : FiniteDimensional K σ.fieldRange := σ.toLinearMap.finiteDimensional_range
    σ.fieldRange.fixingSubgroup_isOpen

/-- The subgroup underlying `galoisSubgroup K L σ` is the fixing subgroup of the image of `σ`. -/
@[simp]
theorem galoisSubgroup_toSubgroup :
    (galoisSubgroup K L σ).toSubgroup = σ.fieldRange.fixingSubgroup :=
  (rfl)

/-- **The index of `galoisSubgroup K L σ` is the degree `[L : K]`.** -/
theorem galoisSubgroup_index : (galoisSubgroup K L σ).toSubgroup.index = Module.finrank K L := by
  rw [galoisSubgroup_toSubgroup, ← finrank_eq_fixingSubgroup_index]
  exact (AlgEquiv.ofInjectiveField σ).toLinearEquiv.finrank_eq.symm

/-- **The subgroup of `G_K` fixing `σ(L)` has finite index**, namely `[L : K]`. This is what
discharges the finite-index hypothesis of corestriction and of the other operations of Galois
cohomology indexed by a subgroup of `G_K`. -/
instance finiteIndex_fixingSubgroup_fieldRange :
    (σ.fieldRange.fixingSubgroup : Subgroup (AbsoluteGaloisGroup K)).FiniteIndex :=
  ⟨by rw [← galoisSubgroup_toSubgroup, galoisSubgroup_index]; exact Module.finrank_pos.ne'⟩

/-- **The subgroup of `G_K` fixing `σ(L)` is open**, `galoisSubgroup K L σ` read as a plain
subgroup. -/
theorem isOpen_fixingSubgroup_fieldRange :
    IsOpen (σ.fieldRange.fixingSubgroup : Set (AbsoluteGaloisGroup K)) :=
  galoisSubgroup_toSubgroup K L σ ▸ (galoisSubgroup K L σ).isOpen

/-! ### The isomorphism with the absolute Galois group of `L` -/

/-- **The absolute Galois group of `L` is the open subgroup of `G_K` cut out by `σ`**, as
topological groups: conjugation by the identification `separableClosureRingEquiv K L σ` of separable
closures is an isomorphism `G_L ≃ₜ* galoisSubgroup K L σ` for the Krull topologies. It is
`absoluteGaloisGroupEquivFixingSubgroup K L σ` read at the open subgroup. -/
def galoisSubgroupEquiv : AbsoluteGaloisGroup L ≃ₜ* ↥(galoisSubgroup K L σ).toSubgroup :=
  absoluteGaloisGroupEquivFixingSubgroup K L σ

/-- `galoisSubgroupEquiv K L σ` conjugates by the identification of separable closures. -/
@[simp]
theorem galoisSubgroupEquiv_apply (g : AbsoluteGaloisGroup L) (y : SeparableClosure K) :
    (galoisSubgroupEquiv K L σ g : AbsoluteGaloisGroup K) y =
      separableClosureRingEquiv K L σ (g ((separableClosureRingEquiv K L σ).symm y)) :=
  absoluteGaloisGroupEquivFixingSubgroup_apply K L σ g y

/-! ### The embedding of Mathlib's absolute Galois groups -/

/-! ### Normal extensions: the quotient by the open subgroup -/

section Normal

variable [Normal K L]

omit [FiniteDimensional K L] in
/-- **The Galois group of a normal extension `L` embedded by `σ` is the quotient of `G_K` by the
subgroup fixing `σ(L)`**: `TauCeti.quotientFixingSubgroupEquiv` for the intermediate field `σ(L)`,
read on `L` through `σ`. It sends the class of `g` to its restriction `σ.restrictNormalHom g`
along `σ` (`quotientFixingSubgroupFieldRangeEquiv_mk`). -/
def quotientFixingSubgroupFieldRangeEquiv :
    AbsoluteGaloisGroup K ⧸ σ.fieldRange.fixingSubgroup ≃* Gal(L/K) :=
  (quotientFixingSubgroupEquiv K (SeparableClosure K) σ.fieldRange).toMulEquiv.trans
    (AlgEquiv.autCongr σ.equivFieldRange).symm

omit [FiniteDimensional K L] in
/-- The isomorphism `quotientFixingSubgroupFieldRangeEquiv` sends the class of `g` to its
restriction `σ.restrictNormalHom g`. -/
@[simp]
theorem quotientFixingSubgroupFieldRangeEquiv_mk (g : AbsoluteGaloisGroup K) :
    quotientFixingSubgroupFieldRangeEquiv K L σ g = σ.restrictNormalHom g := by
  rw [quotientFixingSubgroupFieldRangeEquiv, MulEquiv.trans_apply]
  refine (congrArg (AlgEquiv.autCongr σ.equivFieldRange).symm
    (quotientFixingSubgroupEquiv_mk g)).trans (σ.restrictNormalHom_eq_iff.2 fun x ↦ ?_).symm
  simp only [AlgEquiv.autCongr_symm, AlgEquiv.autCongr_apply, AlgEquiv.trans_apply,
    AlgEquiv.symm_symm]
  symm
  rw [← AlgHom.equivFieldRange_apply_coe, AlgEquiv.apply_symm_apply,
    AlgEquiv.restrictNormalHom_apply, ← AlgHom.equivFieldRange_apply_coe]

end Normal

/-! ### Finite normal extensions: the open normal subgroup -/

section OpenNormal

variable [Normal K L]

/-- **The level of a finite normal extension**: the subgroup `Gal(Kˢ/σ(L))` of automorphisms of
`Kˢ` fixing `σ(L)`, an open normal subgroup of `Gal(Kˢ/K)` because `L/K` is finite and normal.
Its underlying subgroup is the fixing subgroup of `σ(L)` by definition, so the quotient by it is
the domain of `quotientFixingSubgroupFieldRangeEquiv K L σ`. -/
@[expose] def galoisOpenNormalSubgroup : OpenNormalSubgroup (AbsoluteGaloisGroup K) where
  toSubgroup := σ.fieldRange.fixingSubgroup
  isOpen' := isOpen_fixingSubgroup_fieldRange K L σ
  isNormal' := inferInstance

/-- The subgroup underlying `galoisOpenNormalSubgroup K L σ` is the fixing subgroup of `σ(L)`. -/
@[simp]
theorem galoisOpenNormalSubgroup_toSubgroup :
    (galoisOpenNormalSubgroup K L σ).toSubgroup = σ.fieldRange.fixingSubgroup :=
  (rfl)

end OpenNormal

/-! ### Open subgroups and their fixed fields -/

variable {K} in
/-- **An open subgroup of `G_K` is the subgroup fixing its fixed field**: if the fixed field of
`U` is the intermediate field `E` of `Kˢ/K`, then `U` is the subgroup of `G_K` fixing `E`. -/
theorem toSubgroup_eq_fixingSubgroup_of_fixedField_eq {U : OpenSubgroup (AbsoluteGaloisGroup K)}
    {E : IntermediateField K (SeparableClosure K)} (hU : fixedField U.toSubgroup = E) :
    U.toSubgroup = E.fixingSubgroup := by
  rw [← hU]
  exact (InfiniteGalois.fixingSubgroup_fixedField ⟨U.toSubgroup, U.isClosed⟩).symm

variable {K} in
/-- **The fixed field of an open subgroup of `G_K` is a finite extension of `K`**: the subgroup
fixing it is the open subgroup itself. -/
instance finiteDimensional_fixedField_toSubgroup (U : OpenSubgroup (AbsoluteGaloisGroup K)) :
    FiniteDimensional K (fixedField U.toSubgroup) :=
  IntermediateField.finiteDimensional_fixedField_of_isOpen U.isOpen

variable {K} in
/-- **Products over `G_K ⧸ U` are products over `Gal(E/K)`**: if the fixed field of the open
subgroup `U` is a normal intermediate field `E` of `Kˢ/K`, then restricting coset representatives
to `E` is a bijection `G_K ⧸ U → Gal(E/K)`. So a product over the cosets of `U` of a function of
the restricted representatives is the product of that function over `Gal(E/K)`. -/
theorem prod_restrictNormal_out {M : Type*} [CommMonoid M]
    {U : OpenSubgroup (AbsoluteGaloisGroup K)} {E : IntermediateField K (SeparableClosure K)}
    [Normal K E] (hU : fixedField U.toSubgroup = E)
    [Fintype (AbsoluteGaloisGroup K ⧸ U.toSubgroup)] [Fintype Gal(E/K)] (f : Gal(E/K) → M) :
    ∏ q : AbsoluteGaloisGroup K ⧸ U.toSubgroup,
        f ((q.out : AbsoluteGaloisGroup K).restrictNormal E) = ∏ σ, f σ := by
  let e : AbsoluteGaloisGroup K ⧸ U.toSubgroup ≃ Gal(E/K) :=
    (Subgroup.quotientEquivOfEq (toSubgroup_eq_fixingSubgroup_of_fixedField_eq hU)).trans
      (quotientFixingSubgroupEquiv K (SeparableClosure K) E).toEquiv
  refine Fintype.prod_equiv e _ _ fun q ↦ congrArg f ?_
  -- `e` sends the class of `q.out`, which is `q`, to the restriction of `q.out`.
  conv_rhs => rw [← QuotientGroup.out_eq' q]
  rw [Equiv.trans_apply, Subgroup.quotientEquivOfEq_mk]
  exact (quotientFixingSubgroupEquiv_mk _).symm

/-- **The fixed field of `G_K` is `K`**: the whole of `G_K`, as an open subgroup, has fixed field
the bottom intermediate field of `Kˢ/K`. -/
theorem fixedField_toSubgroup_top :
    fixedField (⊤ : OpenSubgroup (AbsoluteGaloisGroup K)).toSubgroup = ⊥ := by
  rw [OpenSubgroup.toSubgroup_top]
  exact InfiniteGalois.fixedField_bot

variable {K} in
/-- **Every open normal subgroup of `G_K` is the level of a finite Galois subextension**: it is
`galoisOpenNormalSubgroup K E E.val` for its fixed field `E`, an intermediate field of `Kˢ/K`
finite and Galois over `K`. -/
theorem exists_galoisOpenNormalSubgroup_eq (U : OpenNormalSubgroup (AbsoluteGaloisGroup K)) :
    ∃ (E : IntermediateField K (SeparableClosure K)) (_ : FiniteDimensional K E)
      (_ : IsGalois K E), galoisOpenNormalSubgroup K E E.val = U := by
  obtain ⟨E, hE⟩ : ∃ E : IntermediateField K (SeparableClosure K),
      E.fixingSubgroup = U.toSubgroup :=
    ⟨_, InfiniteGalois.fixingSubgroup_fixedField ⟨U.toSubgroup, U.isClosed⟩⟩
  have : FiniteDimensional K E := by
    rw [← InfiniteGalois.isOpen_iff_finite, hE]
    exact U.isOpen
  have : IsGalois K E := by
    rw [← InfiniteGalois.normal_iff_isGalois, hE]
    infer_instance
  refine ⟨E, inferInstance, inferInstance, OpenNormalSubgroup.toSubgroup_injective ?_⟩
  dsimp only
  rw [galoisOpenNormalSubgroup_toSubgroup, IntermediateField.fieldRange_val, hE]

/-! ### The fixing subgroup of the normal closure -/

section FixingNormalClosure

/-- **The open normal subgroup cut out by a finite extension** `L/K`: the subgroup of
`G_K = Gal(Kˢ/K)` fixing the normal closure of `L` in `Kˢ`, that is, fixing the image of every
`K`-embedding of `L` into `Kˢ`. When `L/K` is normal all these images coincide, so this is
`TauCeti.galoisOpenNormalSubgroup K L ι` for every embedding `ι`
(`fixingOpenNormalSubgroup_eq_galoisOpenNormalSubgroup`), with no embedding chosen. -/
def fixingOpenNormalSubgroup : OpenNormalSubgroup (AbsoluteGaloisGroup K) where
  toSubgroup := (normalClosure K L (SeparableClosure K)).fixingSubgroup
  isOpen' := (normalClosure K L (SeparableClosure K)).fixingSubgroup_isOpen
  isNormal' := (InfiniteGalois.normal_iff_isGalois _).2 inferInstance

variable {K L} [Normal K L]

/-- The subgroup underlying `fixingOpenNormalSubgroup K L` is the fixing subgroup of the image of
any `K`-embedding `ι` of the normal extension `L` into `Kˢ`. -/
theorem fixingOpenNormalSubgroup_toSubgroup (ι : L →ₐ[K] SeparableClosure K) :
    (fixingOpenNormalSubgroup K L).toSubgroup = ι.fieldRange.fixingSubgroup := by
  rw [← IntermediateField.normalClosure_eq_fieldRange ι]
  rfl

end FixingNormalClosure

end TauCeti
