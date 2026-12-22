/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.GroupTheory.QuotientGroup.KerEquiv
public import TauCeti.GroupTheory.QuotientGroup.Map
public import TauCeti.Topology.Discrete
public import Backport.Patch.Mathlib.Algebra.Ring.Subsemiring.Basic
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
Generic facts about quotients of groups equipped with a topology. The image of an open subgroup,
its restricted quotient map, and the isomorphism for an open normal subgroup restricted to a
subgroup need only `[SeparatelyContinuousMul G]`. The open normal subgroup correspondence
holds for an arbitrary topology on `G`.
Multiplication on a normal quotient needs `[ContinuousMul G]`. The third isomorphism theorem
holds for arbitrary quotient topologies, without continuity assumptions on the group operations.
The inverse-translation results additionally require `[DiscreteTopology (G ⧸ U)]`.
The preimage of a discrete subgroup of `G ⧸ N`, for a discrete normal subgroup `N`, is discrete when
`G` is a topological group. Neither compactness nor total disconnectedness is needed.

* `TauCeti.QuotientGroup.mapOfLEContinuousMonoidHom`: the continuous quotient homomorphism
  `G ⧸ V →ₜ* G ⧸ U` for normal subgroups `V ≤ U`.
* `Subgroup.quotientOpenSubgroup`: the image of an open subgroup of `G` in `G ⧸ N`, as an open
  subgroup.
* `Subgroup.quotientOpenSubgroupMap`: the quotient homomorphism restricted to an open subgroup.
* `Subgroup.quotientSubgroupOfEquivMap`: for an open normal subgroup `V`, the quotient
  `W ⧸ V.subgroupOf W` is isomorphic, as a topological group, to the image of `W` in `G ⧸ V`.
* `Subgroup.quotientQuotientContinuousMulEquiv`: for normal subgroups `V ≤ W`, the third
  isomorphism theorem `(G ⧸ V) ⧸ W.map (mk' V) ≃ₜ* G ⧸ W`, with its additive version
  `AddSubgroup.quotientQuotientContinuousAddEquiv`.
* `Subgroup.quotientComapMk'ContinuousMulEquiv`: the same theorem for a normal subgroup `D` of
  `G ⧸ V`, `(G ⧸ V) ⧸ D ≃ₜ* G ⧸ D.comap (mk' V)`.
* `Subgroup.quotientContinuousMulEquivOfEq`: quotients by equal normal subgroups are isomorphic
  topological groups.

* `QuotientGroup.instContinuousMul`: jointly continuous multiplication descends to a normal
  quotient without requiring continuous inversion, with an additive counterpart.
* `QuotientGroup.instRegularSpace`: the coset space `G ⧸ K` of a topological group by any
  subgroup, normal or not, is regular, so it is `T3` when `K` is closed.
* `Subgroup.continuous_smul_const`: translation of a fixed coset is continuous.
* `Subgroup.continuous_inv_smul_const`: inverse translation of a fixed coset is
  continuous when the quotient is discrete.
* `Subgroup.continuous_inv_smul`: inverse translation is jointly continuous when
  the quotient is discrete.
* `TauCeti.QuotientGroup.instDiscreteTopology`: the quotient of a discrete group by any subgroup is
  discrete.
* `Subgroup.discreteTopology_comap_mk'`, `Subgroup.instDiscreteTopologyComapMk'`: for a discrete
  normal subgroup `N`, the preimage in `G` of a discrete subgroup of `G ⧸ N` is discrete, and so is
  the preimage of a finite subgroup when `G` is Hausdorff.
* `TauCeti.QuotientGroup.continuous_mapOfLE`: the quotient homomorphism `G ⧸ V →* G ⧸ U` for normal
  subgroups `V ≤ U` is continuous.
* `TauCeti.QuotientGroup.mapOfLEContinuousMonoidHom_mk`: the continuous quotient homomorphism
  sends the class of `g` modulo `V` to its class modulo `U`.
* `OpenSubgroup.isClopen_image_mk`: the image of an open subgroup of `G` under the
  quotient map `G → G ⧸ N` is clopen.
* `Subgroup.instFiniteIndexQuotientOpenSubgroup`, `Subgroup.instCompactSpaceQuotientOpenSubgroup`:
  the image in `G ⧸ N` of an open subgroup of finite index, respectively compact, has finite
  index, respectively is compact.
* `Subgroup.comapMk'OpenNormalOrderIso`: open normal subgroups of `G ⧸ N` correspond
  to the open normal subgroups of `G` containing `N`.
* `Subgroup.compactSpace_quotient_map`: the image of a subgroup with compact coset space under a
  continuous surjective homomorphism has compact coset space.
-/

public section

namespace QuotientGroup

/-- A normal quotient inherits jointly continuous multiplication without requiring continuous
inversion. The proof is adapted from the multiplication component of Mathlib's
`QuotientGroup.instIsTopologicalGroup`. -/
@[to_additive /-- An additive quotient inherits jointly continuous addition without requiring
continuous negation. The proof is adapted from the addition component of Mathlib's
`QuotientAddGroup.instIsTopologicalAddGroup`. -/]
instance instContinuousMul {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
    (N : Subgroup G) [N.Normal] : ContinuousMul (G ⧸ N) where
  continuous_mul := by
    rw [← (isOpenQuotientMap_mk.prodMap isOpenQuotientMap_mk).continuous_comp_iff]
    exact continuous_mk.comp continuous_mul

end QuotientGroup

namespace Subgroup

open TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]

/-- Translation of a fixed left coset is continuous under separate continuity of multiplication. -/
theorem continuous_smul_const (U : Subgroup G) (u : G ⧸ U) :
    Continuous (fun γ : G => γ • u) := by
  convert QuotientGroup.continuous_mk.comp (continuous_mul_const u.out) using 1
  ext γ
  exact (MulAction.Quotient.mk_smul_out U γ u).symm

/-- Inverse translation of a fixed coset is continuous when the coset quotient is discrete. -/
theorem continuous_inv_smul_const (U : Subgroup G) [DiscreteTopology (G ⧸ U)]
    (u : G ⧸ U) : Continuous (fun γ : G => γ⁻¹ • u) := by
  simpa only [MulAction.toPerm_symm_apply] using continuous_equiv_symm_apply
    (f := fun γ : G => (MulAction.toPerm γ : G ⧸ U ≃ G ⧸ U))
    (fun v => continuous_smul_const U v) u

/-- Inverse translation on a discrete coset quotient is jointly continuous. -/
theorem continuous_inv_smul (U : Subgroup G) [DiscreteTopology (G ⧸ U)] :
    Continuous (fun p : G × (G ⧸ U) => p.1⁻¹ • p.2) :=
  continuous_prod_of_discrete_right.mpr fun u => by
    simpa using continuous_inv_smul_const U u

end Subgroup

namespace TauCeti

namespace QuotientGroup

section Discrete

variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]

/-- The quotient of a discrete group by any subgroup is discrete. This is Mathlib's
`QuotientGroup.discreteTopology` read as an instance: in a discrete group every subgroup is open. -/
@[to_additive TauCeti.QuotientAddGroup.instDiscreteTopology /-- The quotient of a discrete
additive group by any additive subgroup is discrete. This is Mathlib's
`QuotientAddGroup.discreteTopology` read as an instance: in a discrete additive group every
additive subgroup is open. -/]
instance instDiscreteTopology (H : Subgroup G) : DiscreteTopology (G ⧸ H) :=
  haveI : ContinuousMul G := ⟨continuous_of_discreteTopology⟩
  QuotientGroup.discreteTopology (isOpen_discrete _)

end Discrete

section MapOfLE

variable {G : Type*} [Group G] [TopologicalSpace G] {U V : Subgroup G} [U.Normal] [V.Normal]

end MapOfLE

end QuotientGroup

end TauCeti

namespace OpenSubgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G] {N : Subgroup G}

end OpenSubgroup

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] {N : Subgroup G}
  [N.Normal]

end Subgroup

namespace OpenNormalSubgroup

variable {G : Type*} [Group G] [TopologicalSpace G] {N : Subgroup G}
  [N.Normal]

end OpenNormalSubgroup

namespace Subgroup

section OpenSubgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G] (N : Subgroup G)
  [N.Normal]

end OpenSubgroup

section SubgroupOf

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]

end SubgroupOf

section ThirdIso

variable {G : Type*} [Group G] [TopologicalSpace G]

end ThirdIso

section DiscreteComap

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

end DiscreteComap

end Subgroup
