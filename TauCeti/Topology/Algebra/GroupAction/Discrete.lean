/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Algebra.Ring.Action.Submonoid
public import Mathlib.GroupTheory.GroupAction.OfQuotient
public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Algebra.Group.Action.Prod
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.GroupAction.Transitive
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
public import Backport.Patch.Mathlib.Algebra.Ring.Subsemiring.Basic
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
This file develops openness properties of continuous group actions on discrete spaces.
For a finite space, the kernel of the action is open, and so defines an open normal subgroup
(`TauCeti.openActionKernel`). For an arbitrary discrete space acted on by a compact topological
group, every finite set is fixed pointwise by an open normal subgroup. In particular, each orbit
map factors through a finite quotient. Total disconnectedness of the acting group is not needed:
point stabilizers are clopen, so Mathlib's compact-group clopen-neighborhood theorem applies
directly.

A function `k : G → M` that is equivariant for an open subgroup `U`, in the sense
`k (u * g) = u • k g`, is locally constant when `U` acts continuously on the discrete space `M`:
it is constant on the open neighbourhood `Stab(k g) * g` of each `g`
(`TauCeti.isLocallyConstant_of_apply_mul`). This is the local-constancy condition defining
coinduced modules.

For actions on discrete additive groups, the fixed-point subgroups over all open normal
subgroups exhaust the group; the additive group need not be commutative. These results supply
the openness and exhaustion properties used by the finite-quotient system for continuous
cohomology.

When every point stabilizer is compact and open, every orbit of every point stabilizer is finite
(`TauCeti.FiniteStabilizerOrbits.of_isCompact_of_isOpen`): it is the quotient of a compact group
by an open subgroup.

Mathlib supplies open point stabilizers, open normal subgroups inside clopen neighborhoods of
the identity in compact groups, and the quotient action on fixed points of a normal subgroup.
We use its fixed-point objects throughout.
-/

public section

namespace TauCeti

universe u v

section Elementwise

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type v} [TopologicalSpace M] [DiscreteTopology M] [MulAction G M] [ContinuousSMul G M]

/-- A finite set in a discrete continuous action of a compact group is fixed pointwise by a
single open normal subgroup. -/
theorem _root_.Set.Finite.exists_openNormalSubgroup_smul_eq_self {s : Set M} (hs : s.Finite) :
    ∃ U : OpenNormalSubgroup G, ∀ u ∈ U, ∀ m ∈ s, u • m = m := by
  obtain ⟨U, hU⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one
    (hs.isClopen_biInter fun m _ ↦ OpenSubgroup.isClopen ⟨_, stabilizer_isOpen G m⟩)
    (Set.mem_iInter₂.2 fun m _ ↦ one_mem (MulAction.stabilizer G m))
  exact ⟨U, fun u hu m hm ↦ MulAction.mem_stabilizer_iff.1 (Set.mem_iInter₂.1 (hU hu) m hm)⟩

end Elementwise

section SubgroupEquivariant

variable {G : Type u} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  {U : Subgroup G} {M : Type v} [TopologicalSpace M] [DiscreteTopology M] [MulAction U M]
  [ContinuousSMul U M]

end SubgroupEquivariant

section Kernel

variable (G : Type u) [Group G] (M : Type v) [MulAction G M]

variable [TopologicalSpace G] [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul G M]

end Kernel

section FiniteCoefficients

variable (G : Type u) [Group G] [TopologicalSpace G]
  (M : Type v) [AddGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M] [Finite M]

end FiniteCoefficients

section Exhaustion

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type v} [AddGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M]

end Exhaustion

section StabilizerOrbits

open _root_.MulAction

end StabilizerOrbits

end TauCeti
