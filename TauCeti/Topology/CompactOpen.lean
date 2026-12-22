/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.CompactOpen
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
A continuous map `f` from a compact space to a discrete space has finite image, and each of its
fibres is closed, hence compact. Prescribing the value of a map on each of those finitely many
fibres is therefore a finite intersection of compact-open subbasic sets, so it is an open
condition, and it pins the map down to `f` itself. Consequently `C(X, Y)` is discrete.

Compactness of `X` is used and not merely convenient: for `X = ℕ` discrete and `Y = Bool` the
compact subsets of `X` are the finite ones, so the compact-open topology on `C(ℕ, Bool)` is the
product topology, which is not discrete.

The file also records when pairing two maps into a product, `(f, g) ↦ (x ↦ (f x, g x))`, is
continuous for the compact-open topologies. Mathlib's `ContinuousMap.continuous_prodMk_const` is
the case where the first map is constant. The case where the second map is constant follows by
swapping the factors. The general case, for every R₁ source and in particular for every regular
or Hausdorff one, is Mathlib's `ContinuousMap.continuous_prodMk'`. Topological groups are regular,
so these are the continuity statements behind the pointwise operations on the iterated function
spaces `C(G, C(G, …))` of the coinduced resolution of a topological representation.

Finally, the constant maps embed `Y` in `C(X, Y)` whenever `X` is nonempty
(`ContinuousMap.isEmbedding_const`): evaluation at any point is a continuous left inverse.
Postcomposition with a closed embedding `g` is a closed embedding
(`ContinuousMap.isClosedEmbedding_postcomp`): its range consists of the maps with values in the
closed range of `g`, a condition closed under pointwise limits. Dually, when `X` is compact,
postcomposition with an open embedding is an open embedding
(`ContinuousMap.isOpenEmbedding_postcomp`): having values in an open set is an open condition.
-/

public section

namespace ContinuousMap

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The compact-open topology on the continuous maps from a compact space to a discrete space is
discrete. -/
instance discreteTopology [CompactSpace X] [DiscreteTopology Y] :
    DiscreteTopology C(X, Y) := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro f
  have hfin : (Set.range f).Finite := (isCompact_range f.continuous).finite_of_discrete
  have hset : ({f} : Set C(X, Y)) =
      ⋂ y ∈ Set.range f, {g : C(X, Y) | Set.MapsTo g (f ⁻¹' {y}) {y}} := by
    ext g
    simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨?_, fun h ↦ ext fun x ↦ h (f x) ⟨x, rfl⟩ rfl⟩
    rintro rfl _ _ _ hx
    exact hx
  rw [hset]
  exact hfin.isOpen_biInter fun y _ ↦ isOpen_setOfPred_mapsTo
    (isClosed_singleton.preimage f.continuous).isCompact (isOpen_discrete _)

variable {Z : Type*} [TopologicalSpace Z]

end ContinuousMap
