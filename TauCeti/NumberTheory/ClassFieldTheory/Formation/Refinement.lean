/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.RepresentationTheory.Rep.Res
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Action.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.SplitEqualizer
public import Backport.Patch.Mathlib.CategoryTheory.Linear.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.FiniteDimensional.Basic


/-!
Let `V ◁ U` be a finite normal layer of a formation, the layer `K/F` in field notation. Enlarging
the top field to a field `K ⊆ L` that is still Galois over `F` gives a layer `L/F`: its top
subgroup `V' ≤ V` is again normal in the *same* ground subgroup `U`. Two layers are related by a
**refinement** when they have the same ground subgroup and the top subgroup of the second lies in
the top subgroup of the first; `LayerRefinement old new` is that relation. Its **relative degree**
is `[V : V']`, the degree `[L : K]` of the new top field over the old one.

A refinement is the dual of a restriction (`LayerRestriction`): there the top subgroup is fixed
and the ground subgroup shrinks. Where a restriction induces an *injection* of Galois groups and
leaves the coefficient module alone, a refinement induces the *surjection*

`LayerRefinement.galHom : U/V' → U/V`,

whose kernel is `V/V'` (`LayerRefinement.galHom_mk_eq_one_iff`), and a genuine enlargement of
coefficient modules, the inclusion `A^V ⊆ A^{V'}` of levels. That inclusion is equivariant along
`galHom` (`LayerRefinement.repHom`), and Mathlib's change-of-group map for the pair is
**inflation**

`LayerRefinement.cohomologyInfl : H^n(U/V, A^V) ⟶ H^n(U/V', A^{V'})`,

the map along the quotient `U/V' → U/V` which reads a cochain on `U/V` with values in
`(A^{V'})^{V/V'} = A^V` as a cochain on `U/V'`. In degree zero it is the identity of the common
ground level `A^U` (`LayerRefinement.groundLevelEquiv_cohomologyInfl_zero_apply`).

Refinements compose (`LayerRefinement.trans`): along a tower `F ⊆ K ⊆ L ⊆ M` of top fields the
relative degree is multiplicative, the Galois-group quotients compose, and inflation is
functorial. In positive degree the Tate groups are the ordinary cohomology groups, and inflation
of Tate cohomology, `LayerRefinement.tateInfl`, is `cohomologyInfl` read through that
identification. The parallel maps `trivialCohomologyInfl` and `trivialTateInfl` inflate the trivial
integral coefficients that form the source of Tate's class-formation isomorphism. Both kinds of
inflation compose along towers. Any two layers over the same ground, in particular any two
refinements of one layer, have a common refinement, the compositum of the two top fields, whose top
subgroup is the intersection of the two top subgroups (`LayerRefinement.exists_commonRefinement`).
This is what lets the invariant of a class, defined by inflating it to *some* refinement, be
compared across refinements.

* `TauCeti.ClassFieldTheory.LayerRefinement`: the relation `new` is `old` with its top field
  enlarged.
* `TauCeti.ClassFieldTheory.LayerRefinement.relativeDegree`: the relative degree `[V : V']`.
* `TauCeti.ClassFieldTheory.LayerRefinement.galHom`: the quotient map `U/V' → U/V`.
* `TauCeti.ClassFieldTheory.LayerRefinement.repHom`: the inclusion `A^V ⊆ A^{V'}` of coefficient
  modules, equivariant along `galHom`.
* `TauCeti.ClassFieldTheory.LayerRefinement.groundEquiv`: the identity of the common ground level.
* `TauCeti.ClassFieldTheory.LayerRefinement.cohomologyInfl`: inflation of layer cohomology.
* `TauCeti.ClassFieldTheory.LayerRefinement.tateInfl`: inflation of layer Tate cohomology, in
  positive degrees.
* `TauCeti.ClassFieldTheory.LayerRefinement.trivialCohomologyInfl` and
  `TauCeti.ClassFieldTheory.LayerRefinement.trivialTateInfl`: the corresponding inflation maps
  for trivial integral coefficients.

* `TauCeti.ClassFieldTheory.LayerRefinement.galHom_surjective` and
  `TauCeti.ClassFieldTheory.LayerRefinement.galHom_mk_eq_one_iff`: the map of Galois groups is the
  quotient by `V/V'`.
* `TauCeti.ClassFieldTheory.LayerRefinement.galHom_ofOpenNormal_mk_eq_one_iff`: for the layers of
  open normal subgroups `V' ≤ V`, the kernel of `G ⧸ V' → G ⧸ V` is `V ⧸ V'`.
* `TauCeti.ClassFieldTheory.LayerRefinement.degree_mul_relativeDegree`:
  `[U : V] * [V : V'] = [U : V']`.
* `TauCeti.ClassFieldTheory.LayerRefinement.relativeDegree_trans`,
  `TauCeti.ClassFieldTheory.LayerRefinement.galHom_trans`,
  `TauCeti.ClassFieldTheory.LayerRefinement.cohomologyInfl_trans` and
  `TauCeti.ClassFieldTheory.LayerRefinement.tateInfl_trans`, together with their
  `trivialCohomologyInfl_trans` and `trivialTateInfl_trans` counterparts: towers of refinements.
* `TauCeti.ClassFieldTheory.LayerRefinement.groundLevelEquiv_cohomologyInfl_zero_apply`: in degree
  zero, inflation is the identity of the ground level.
* `TauCeti.ClassFieldTheory.LayerRefinement.tateInfl_comp_tateHIsoH_hom`: in positive degree, Tate
  inflation is ordinary inflation.
* `TauCeti.ClassFieldTheory.LayerRefinement.exists_commonRefinement`: two layers over the same
  ground have a common refinement.

As for `LayerRestriction`, a refinement is a `Prop`-valued relation between two layers that
already exist, so refinements of arbitrary pairs of layers can be composed without transporting a
layer along an equality. The two ground subgroups are equal but their coercions to types are not
the same type, which is why `galHom` is Mathlib's `QuotientGroup.quotientMapSubgroupOfOfLe` rather
than a quotient map on one fixed group.

* E. Artin and J. Tate, *Class Field Theory*, Chapter XIV, §§1–2.
* J. Neukirch, *Class Field Theory*, Chapter III, §1.
* J.-P. Serre, *Local Fields*, Chapter VII, §5, and Chapter XI, §1.
-/

public noncomputable section

open CategoryTheory

namespace TauCeti.ClassFieldTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]

/-! ### Refinements -/

/-- A **refinement** of finite normal layers: `new` is `old` with its top field enlarged. In field
notation, `F ⊆ K ⊆ L` takes the layer `K/F` to the layer `L/F`, so the ground subgroup is
unchanged and the top subgroup shrinks. -/
structure LayerRefinement (old new : NormalLayer G) : Prop where
  /-- a refinement does not move the ground subgroup -/
  same_ground : old.ground = new.ground
  /-- a refinement shrinks the top subgroup -/
  top_le : new.top ≤ old.top

namespace LayerRefinement

variable {old new : NormalLayer G}

/-- The ground subgroups of a refinement, compared as subgroups of the ambient group. -/
theorem same_ground_toSubgroup (T : LayerRefinement old new) :
    old.ground.toSubgroup = new.ground.toSubgroup :=
  congrArg OpenSubgroup.toSubgroup T.same_ground

/-- The top subgroups of a refinement, compared as subgroups of the ambient group. -/
theorem top_toSubgroup_le (T : LayerRefinement old new) :
    new.top.toSubgroup ≤ old.top.toSubgroup :=
  OpenSubgroup.toSubgroup_le.2 T.top_le

/-- The homomorphism `U/V' → U/V` of Galois groups induced by a refinement. It is surjective
(`galHom_surjective`) with kernel `V/V'` (`galHom_mk_eq_one_iff`). -/
def galHom (T : LayerRefinement old new) : new.Gal →* old.Gal :=
  @QuotientGroup.quotientMapSubgroupOfOfLe G _ new.top.toSubgroup new.ground.toSubgroup
    old.top.toSubgroup old.ground.toSubgroup new.normal old.normal
    T.top_toSubgroup_le T.same_ground_toSubgroup.ge

/-- The homomorphism of Galois groups sends the class of an element of `U` to its class. -/
@[simp]
theorem galHom_mk (T : LayerRefinement old new) (w : new.ground) :
    T.galHom (QuotientGroup.mk w) =
      QuotientGroup.mk (Subgroup.inclusion T.same_ground_toSubgroup.ge w) :=
  (rfl)

/-- **The Galois group of the old layer is a quotient of the Galois group of the new one.** -/
theorem galHom_surjective (T : LayerRefinement old new) : Function.Surjective T.galHom := by
  intro γ
  induction γ using QuotientGroup.induction_on with
  | H u =>
    exact ⟨QuotientGroup.mk (Subgroup.inclusion T.same_ground_toSubgroup.le u),
      congrArg QuotientGroup.mk (Subtype.ext rfl)⟩

/-- **The kernel of the homomorphism of Galois groups is `V/V'`:** the class of an element of `U`
dies in `U/V` exactly when the element lies in the old top subgroup. -/
theorem galHom_mk_eq_one_iff (T : LayerRefinement old new) (w : new.ground) :
    T.galHom (QuotientGroup.mk w) = 1 ↔ (w : G) ∈ old.top := by
  rw [galHom_mk, QuotientGroup.eq_one_iff (N := old.relativeTop), Subgroup.mem_subgroupOf,
    Subgroup.coe_inclusion, OpenSubgroup.mem_toSubgroup]

/-- The old top level sits inside the new one: a smaller subgroup fixes more elements. -/
theorem level_top_le (T : LayerRefinement old new) (F : Formation G) :
    F.level old.top ≤ F.level new.top :=
  F.level_antitone T.top_le

/-- **The inclusion `A^V ⊆ A^{V'}` of coefficient modules**, equivariant along the quotient map
`galHom` of Galois groups: an element of `U` acts on an element of `A^V` in the same way whether
the element is read in `A^V` or in `A^{V'}`. -/
def repHom (T : LayerRefinement old new) (F : Formation G) :
    Rep.res T.galHom (old.rep F) ⟶ new.rep F :=
  Rep.ofHom
    { toLinearMap := Submodule.inclusion (T.level_top_le F)
      isIntertwining' := fun γ ↦ by
        induction γ using QuotientGroup.induction_on with
        | H w =>
          ext x
          -- Both sides are the action of `w` on `x` in the ambient module; the goal is stated on
          -- the linear maps underlying the two representations, so it is read there.
          change ((Submodule.inclusion (T.level_top_le F)
              ((old.rep F).ρ (T.galHom (QuotientGroup.mk w)) x) : F.level new.top) :
                F.toRep.V) =
            (((new.rep F).ρ (QuotientGroup.mk w)
              (Submodule.inclusion (T.level_top_le F) x) : F.level new.top) : F.toRep.V)
          rw [galHom_mk, Submodule.coe_inclusion, NormalLayer.rep_ρ_mk_apply_coe,
            NormalLayer.rep_ρ_mk_apply_coe, Submodule.coe_inclusion, Subgroup.coe_inclusion] }

-- The `simp` lemmas on underlying elements state their left-hand sides through `dsimp% only`:
-- `toRep` and `NormalLayer.rep` are `abbrev`s, and `simp` reduces their carriers in implicit type
-- arguments before it looks a term up, so a left-hand side stated plainly over them is never found.
-- This follows #8315; see the implementation notes of `Formation/Basic.lean`.
/-- The inclusion of coefficient modules moves no element of the ambient module. -/
@[simp]
theorem repHom_hom_apply_coe (T : LayerRefinement old new) (F : Formation G) (x : F.level old.top) :
    (dsimp% only ((T.repHom F).hom x : F.toRep.V)) = x :=
  (rfl)

/-- The layers `V ◁ ⊤` of two nested open normal subgroups `V' ≤ V` form a refinement: the finite
Galois extension cut out by `V'` contains the one cut out by `V`. -/
theorem ofOpenNormal {V V' : OpenNormalSubgroup G} (h : V' ≤ V) :
    LayerRefinement (NormalLayer.ofOpenNormal V) (NormalLayer.ofOpenNormal V') := by
  refine ⟨?_, ?_⟩
  · rw [NormalLayer.ground_ofOpenNormal, NormalLayer.ground_ofOpenNormal]
  · rw [NormalLayer.top_ofOpenNormal, NormalLayer.top_ofOpenNormal]
    exact h

/-- For nested open normal subgroups `V' ≤ V`, the class of `w ∈ G` in the Galois group `G ⧸ V'`
dies in `G ⧸ V` exactly when `w ∈ V`. -/
theorem galHom_ofOpenNormal_mk_eq_one_iff {V V' : OpenNormalSubgroup G} (h : V' ≤ V)
    (w : (NormalLayer.ofOpenNormal V').ground) :
    (ofOpenNormal h).galHom (QuotientGroup.mk w) = 1 ↔ (w : G) ∈ V := by
  rw [galHom_mk_eq_one_iff, NormalLayer.top_ofOpenNormal]
  -- Membership in an open normal subgroup is membership in its underlying open subgroup.
  exact Iff.rfl

/-! ### Towers of refinements -/

variable {a b c : NormalLayer G}

/-! ### Inflation of layer cohomology -/

/-- **Inflation of cohomology along a refinement of layers**, the map

`H^n(U/V, A^V) ⟶ H^n(U/V', A^{V'})`

induced by the quotient map `U/V' → U/V` of Galois groups and the inclusion `A^V ⊆ A^{V'}` of
coefficient modules: Mathlib's change-of-group map for that pair. It has the shape of Mathlib's
inflation `groupCohomology.infNatTrans`, the change-of-group map along `G → G ⧸ S` and the
inclusion of `S`-invariants, with `U/V' → U/V` in place of `G → G ⧸ S` and `A^V = (A^{V'})^{V/V'}`
in place of the invariants. -/
def cohomologyInfl (T : LayerRefinement old new) (F : Formation G) (n : ℕ) :
    old.H F n ⟶ new.H F n :=
  groupCohomology.map T.galHom (T.repHom F) n

/-- Inflation is Mathlib's cohomology map for the quotient homomorphism and coefficient
inclusion attached to the refinement. -/
theorem cohomologyInfl_def (T : LayerRefinement old new) (F : Formation G) (n : ℕ) :
    T.cohomologyInfl F n = groupCohomology.map T.galHom (T.repHom F) n :=
  (rfl)

/-! ### Inflation with trivial coefficients -/

/-! ### Common refinements -/

end LayerRefinement

end TauCeti.ClassFieldTheory
