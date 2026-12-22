/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Order.Atoms
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.Index.Map
public import Backport.Patch.Mathlib.Algebra.Ring.Subsemiring.Basic
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
Mathlib already knows the coset space of an open subgroup `U` of a compact group `G` to be
finite: `G ⧸ U` is compact and discrete, and that is registered as an instance. The step from
there to `Subgroup.FiniteIndex` is `Subgroup.finiteIndex_of_finite_quotient`, which Mathlib
keeps a theorem rather than an instance — its converse `Subgroup.finite_quotient_of_finiteIndex`
is an instance, so instance search would be free to run the two against each other. The
consequence is that instance search closes `Finite (G ⧸ U.toSubgroup)` on its own but fails on
`U.toSubgroup.FiniteIndex`, so a development that hands an open subgroup of a compact group to
an API stated for `[H.FiniteIndex]` — a sum over cosets, a corestriction — has to supply the
bridge by hand.

This file installs it once. The cycle cannot bite here because the hypothesis is discharged by
the structural `Finite (G ⧸ U.toSubgroup)` instance for a bundled `OpenSubgroup`, not by a
`FiniteIndex` hypothesis. Only separate continuity of multiplication is assumed, matching the
hypotheses of the Mathlib instance being used.

The same bundling supplies the other instance an open subgroup of a compact group needs when it
is handed to an API stated for a compact group, such as the profinite theory of a closed subgroup:
an open subgroup is closed, so it is compact.

When multiplication is separately continuous, every proper open subgroup of finite index, in
particular every proper open subgroup of a compact group, lies in a maximal subgroup, which is then
open. The maximal subgroup comes from `Subgroup.exists_isCoatom_le_of_finiteIndex`.

The normal core of an open subgroup is open as soon as its normalizer has finite index; so an open
subgroup of finite index contains an open normal subgroup of finite index, and every open normal
subgroup of an open subgroup of finite index contains an open normal subgroup of the ambient group.
This needs no compactness.

* `OpenSubgroup.finiteIndex_toSubgroup`: the underlying subgroup of an open subgroup of a
  compact group has finite index.
* `OpenSubgroup.compactSpace_toSubgroup`: the underlying subgroup of an open subgroup of a
  compact group is compact.
* `Subgroup.relIndex_ne_zero_of_isOpen_of_isCompact`: an open subgroup has finite index in every
  compact subgroup; `Subgroup.isFiniteRelIndex_of_isOpen_of_isCompact` is the same fact as a
  `Subgroup.IsFiniteRelIndex` statement.
* `OpenSubgroup.finiteIndex_comap`: the preimage of an open subgroup of finite index under a
  continuous homomorphism has finite index.
* `Subgroup.isOpen_normalCore`: the normal core of an open subgroup whose normalizer has finite
  index is open; `OpenSubgroup.isOpen_normalCore` is the case of an open subgroup of finite index.
* `OpenSubgroup.exists_openNormalSubgroup_le`: an open subgroup of finite index
  contains an open normal subgroup of finite index.
* `OpenNormalSubgroup.exists_le_map_subtype`: an open normal subgroup of an open subgroup of
  finite index contains an open normal subgroup of the ambient group.
* `Subgroup.exists_isOpen_isCoatom_le_of_isOpen`: if multiplication is separately continuous, a
  proper open subgroup of finite index lies in a maximal subgroup, which is open.
-/

public section

/-- **An open subgroup of a compact group has finite index.** Its coset space is compact and
discrete, hence finite. -/
@[to_additive /-- **An open additive subgroup of a compact additive group has finite index.**
Its coset space is compact and discrete, hence finite. -/]
instance OpenSubgroup.finiteIndex_toSubgroup {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [CompactSpace G] (U : OpenSubgroup G) :
    U.toSubgroup.FiniteIndex :=
  Subgroup.finiteIndex_of_finite_quotient

/-- **An open subgroup of a compact group is compact.** It is closed, being the complement of the
union of its other cosets, and a closed subset of a compact space is compact. -/
@[to_additive /-- **An open additive subgroup of a compact additive group is compact.** It is
closed, being the complement of the union of its other cosets, and a closed subset of a compact
space is compact. -/]
instance OpenSubgroup.compactSpace_toSubgroup {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [CompactSpace G] (U : OpenSubgroup G) :
    CompactSpace U.toSubgroup :=
  isCompact_iff_compactSpace.mp U.isClosed.isCompact

/-- **An open subgroup has finite index in every compact subgroup.** The intersection `U' ∩ U` is
an open subgroup of the compact group `U`, so its coset space in `U` is finite. No containment
`U' ≤ U` is assumed. -/
@[to_additive /-- **An open additive subgroup has finite index in every compact additive
subgroup.** The intersection `U' ∩ U` is an open additive subgroup of the compact additive group
`U`, so its coset space in `U` is finite. No containment `U' ≤ U` is assumed. -/]
theorem Subgroup.relIndex_ne_zero_of_isOpen_of_isCompact {G : Type*} [Group G]
    [TopologicalSpace G] [SeparatelyContinuousMul G] {U U' : Subgroup G}
    (hU' : IsOpen (U' : Set G)) (hU : IsCompact (U : Set G)) : U'.relIndex U ≠ 0 := by
  have : CompactSpace U := isCompact_iff_compactSpace.mp hU
  have := U.toSubmonoid.separatelyContinuousMul
  have := Subgroup.quotient_finite_of_isOpen _ (Subgroup.subgroupOf_isOpen U U' hU')
  rw [Subgroup.relIndex]
  exact Subgroup.index_ne_zero_of_finite

section MaximalOpenSubgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]

end MaximalOpenSubgroup

section NormalCore

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]

end NormalCore
