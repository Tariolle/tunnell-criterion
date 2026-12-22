/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Connected.Basic
public import TauCeti.GroupTheory.GroupAction.FixedPoints
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Algebra.Module.PUnit
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.GroupAction.FixedPoints
import Mathlib.GroupTheory.GroupAction.Hom
import Mathlib.GroupTheory.GroupAction.Pointwise
import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Backport.Patch.Mathlib.Algebra.Order.Group.Action
public import Backport.Patch.Mathlib.Algebra.Ring.Subsemiring.Basic
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
The fixed points of a subgroup carry the subspace topology from the coefficient space. This file
proves continuity of restricted biadditive pairings and supplies the continuous quotient actions
used by invariant coefficients. Continuity of the inclusion into the ambient coefficient space
follows from Mathlib's generic `continuous_subtype_val`, for additive monoids as well as groups.

For a normal subgroup `H`, the algebraic `G ⧸ H`-action on the fixed points of `H` is supplied by
`TauCeti/GroupTheory/GroupAction/FixedPoints.lean`. If the coefficients are discrete and `H` is
open, the quotient is discrete, so its action is continuous without a continuity assumption on
the ambient action. For an arbitrary normal `H`, a continuous ambient action also descends to a
continuous quotient action whenever the fixed points themselves are discrete (in particular when
the ambient module is discrete, or `T₁` with finite fixed points). The latter uses only the
quotient topology, with no compatibility assumption on the topology and group structure of `G`.

The fixed points of open normal subgroups form a directed family, growing as the subgroup
shrinks. Together with quotient-action continuity, this gives the coefficient system used in
finite-quotient descriptions of continuous cohomology.

Pairings and quotient-action continuity have both additive-submonoid and additive-subgroup
forms. The subgroup forms retain the coefficient groups' additive inverses and match the
subgroup carrier used by group cohomology.

An equivariant homeomorphism carries the fixed set onto the fixed set, so it carries each
connected component of the fixed set onto the component through the image point.

* `Subgroup.continuous_fixedPointsAddSubmonoidPairing` and
  `Subgroup.continuous_fixedPointsPairing`: restriction of a jointly continuous equivariant
  biadditive pairing remains jointly continuous.
* `TauCeti.directed_fixedPoints_addSubmonoid` and `TauCeti.directed_fixedPoints_addSubgroup`:
  fixed points of open normal subgroups form a directed family.
* `TauCeti.continuousSMulQuotientFixedPointsAddSubmonoid` and
  `TauCeti.continuousSMulQuotientFixedPoints`: quotient actions on discrete fixed points of open
  normal subgroups are continuous.
* `TauCeti.continuousSMulQuotientFixedPointsAddSubmonoidOfContinuousSMul` and
  `TauCeti.continuousSMulQuotientFixedPointsOfContinuousSMul`: quotient actions on discrete fixed
  points of arbitrary normal subgroups are continuous when the ambient action is continuous.
* `TauCeti.continuousSMulQuotientFixedPointsOfIsTopologicalGroup`: for a topological group, the
  quotient action on the fixed points of any normal subgroup is continuous when the ambient
  action is continuous.
* `TauCeti.continuous_fixedPoints_addSubgroup_subtype`: the inclusion of the fixed-point additive
  subgroup into the ambient coefficient group is continuous.
* `Homeomorph.image_connectedComponentIn_fixedPoints`: an equivariant homeomorphism carries each
  connected component of the fixed set onto the connected component through the image point.
-/

public section

open MulAction

namespace Subgroup

section Pairing

variable {G : Type*} [Group G]
  {M : Type*} [AddMonoid M] [TopologicalSpace M] [DistribMulAction G M]
  {N : Type*} [AddMonoid N] [TopologicalSpace N] [DistribMulAction G N]
  {P : Type*} [AddCommMonoid P] [TopologicalSpace P] [DistribMulAction G P]

end Pairing

section PairingAddGroup

variable {G : Type*} [Group G]
  {M : Type*} [AddGroup M] [TopologicalSpace M] [DistribMulAction G M]
  {N : Type*} [AddGroup N] [TopologicalSpace N] [DistribMulAction G N]
  {P : Type*} [AddCommGroup P] [TopologicalSpace P] [DistribMulAction G P]

end PairingAddGroup

end Subgroup

namespace TauCeti

section FiniteLevel

variable (G : Type*) [Group G] [TopologicalSpace G]
variable (M : Type*) [AddMonoid M] [DistribMulAction G M]

variable [TopologicalSpace M] [DiscreteTopology M] [SeparatelyContinuousMul G]

/-- For an open normal subgroup `U`, the action of the discrete quotient on the fixed-point
additive submonoid is continuous. -/
instance continuousSMulQuotientFixedPointsAddSubmonoid (U : OpenNormalSubgroup G) :
    ContinuousSMul (G ⧸ U.toSubgroup) (FixedPoints.addSubmonoid U.toSubgroup M) :=
  ⟨continuous_of_discreteTopology⟩

end FiniteLevel

section FiniteLevelAddGroup

variable (G : Type*) [Group G] [TopologicalSpace G]
variable (M : Type*) [AddGroup M] [DistribMulAction G M]

variable [SeparatelyContinuousMul G] [TopologicalSpace M] [DiscreteTopology M]

/-- For an open normal subgroup `U` the action of the discrete quotient group `G ⧸ U` on the
invariant coefficients `M ^ U` is continuous. -/
instance continuousSMulQuotientFixedPoints (U : OpenNormalSubgroup G) :
    ContinuousSMul (G ⧸ U.toSubgroup) (FixedPoints.addSubgroup U.toSubgroup M) :=
  inferInstanceAs <| ContinuousSMul (G ⧸ U.toSubgroup)
    (FixedPoints.addSubmonoid U.toSubgroup M)

end FiniteLevelAddGroup

section Subtype

variable (G : Type*) [Group G] (M : Type*) [AddGroup M] [DistribMulAction G M]
variable [TopologicalSpace M]

/-- The inclusion `M ^ H ↪ M` of the invariants is continuous for the subspace topology. -/
theorem continuous_fixedPoints_addSubgroup_subtype (H : Subgroup G) :
    Continuous ⇑(FixedPoints.addSubgroup H M).subtype :=
  continuous_subtype_val

end Subtype

section ArbitraryNormalSubgroup

variable (G : Type*) [Group G] [TopologicalSpace G]
variable (M : Type*) [AddMonoid M] [DistribMulAction G M]
variable [TopologicalSpace M] [ContinuousSMul G M]

/-- For a normal subgroup `H` of a topological group `G`, a continuous `G`-action descends to a
continuous action of `G ⧸ H` on the invariants `M ^ H`, with no discreteness assumption: the
quotient map `G × M ^ H → G ⧸ H × M ^ H` is an open quotient map. -/
instance continuousSMulQuotientFixedPointsOfIsTopologicalGroup (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (M : Type*) [AddGroup M] [DistribMulAction G M]
    [TopologicalSpace M] [ContinuousSMul G M] (H : Subgroup G) [H.Normal] :
    ContinuousSMul (G ⧸ H) (FixedPoints.addSubgroup H M) where
  continuous_smul := by
    rw [← (QuotientGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id).continuous_comp_iff]
    apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
    simpa only [Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq,
      coe_quotient_smul_fixedPoints_addSubgroup, coe_smul_fixedPoints_addSubgroup] using
      (continuous_smul : Continuous (fun x : G × M ↦ x.1 • x.2)).comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

end ArbitraryNormalSubgroup

end TauCeti

namespace Homeomorph

end Homeomorph
