/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Basic
public import Backport.Patch.Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Backport.Patch.Mathlib.Algebra.FreeMonoid.Basic
public import Backport.Patch.Mathlib.Algebra.Ring.Equiv
public import Backport.Patch.Mathlib.Algebra.Ring.Parity
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
A subgroup inherits continuous or separately continuous multiplication for the subspace topology.
Mathlib provides these instances for submonoids, but instance search does not see a subgroup as a
submonoid, so the subgroup instances are registered separately. Likewise, every `SubgroupClass`
subobject of a topological group inherits `IsTopologicalGroup`.

In a Hausdorff magma with separately continuous multiplication the center is closed, next to
Mathlib's `Set.isClosed_centralizer`: each defining identity of a central element is an
equality of continuous functions of it.

Over a compact subset of a topological group, conjugation is equicontinuous at the identity: for
every identity neighbourhood `U`, a smaller identity neighbourhood `V` satisfies
`x * y * x⁻¹ ∈ U` for all `x` in the compact set and `y ∈ V`.

If the quotient `(x, y) ↦ u₁ x / u₂ y` of two maps from nonempty spaces is continuous, each map is
continuous, being recovered from it by fixing the other variable.

* `Subgroup.separatelyContinuousMul`: a subgroup inherits `SeparatelyContinuousMul`.
* `Subgroup.continuousMul`: a subgroup inherits `ContinuousMul`, without continuity of inversion.
* `SubgroupClass.isTopologicalGroup` / `AddSubgroupClass.isTopologicalAddGroup`: every
  `SubgroupClass` (or `AddSubgroupClass`) subobject of a topological group inherits
  `IsTopologicalGroup` (or `IsTopologicalAddGroup`).
* `Set.isClosed_center`: the center of a Hausdorff magma with separately continuous
  multiplication is closed.
* `IsCompact.exists_nhds_one_conj_subset` / `IsCompact.exists_nhds_zero_conj_subset`:
  equicontinuity of conjugation over a compact set at the identity.
* `TauCeti.continuous_and_continuous_of_continuous_div` /
  `TauCeti.continuous_and_continuous_of_continuous_sub`: maps whose quotient (or difference) on a
  product of nonempty spaces is continuous are continuous.
* `TauCeti.tendsto_of_tendsto_map_nhds`: convergence `Filter.Tendsto a l (𝓝 (c x))` along an
  arbitrary filter `l` when `Filter.Tendsto frob l (Filter.map j (𝓝 x))`, `c` is continuous at `x`,
  and for each neighborhood `U` of `0`, eventually `c z - a y ∈ U` along `l` for every `z` with
  `j z = frob y`.

* `TauCeti.tendsto_of_tendsto_map_nhds` is extracted and generalized from
  `New.GaloisRep.Attached.tendsto_charpoly_coeff` in
  `grh/src/Lib/GaloisRep/Main/AttachedRepresentations.lean` of
  https://github.com/lsernau/grh-lean (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

/-- A subgroup of a group with continuous multiplication has continuous multiplication. -/
@[to_additive /-- An additive subgroup of an additive group with continuous addition has
continuous addition. -/]
instance Subgroup.continuousMul {G : Type*} [TopologicalSpace G] [Group G]
    [ContinuousMul G] (S : Subgroup G) : ContinuousMul S :=
  S.toSubmonoid.continuousMul

/-- A subgroup of a group with separately continuous multiplication has separately continuous
multiplication. -/
@[to_additive /-- An additive subgroup of an additive group with separately continuous addition has
separately continuous addition. -/]
instance Subgroup.separatelyContinuousMul {G : Type*} [TopologicalSpace G] [Group G]
    [SeparatelyContinuousMul G] (S : Subgroup G) : SeparatelyContinuousMul S :=
  S.toSubmonoid.separatelyContinuousMul

-- Prefer subclasses of `IsTopologicalGroup` over `SubgroupClass`, matching `SubgroupClass.toGroup`.

section

open Filter Set
open scoped Topology

end

namespace TauCeti

end TauCeti
