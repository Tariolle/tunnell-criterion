/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.ContCohomology.Basic
public import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.Algebra.Category.ModuleCat.Topology.Homology
public import TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Basic
public import TauCeti.Topology.CompactOpen
public import Backport.Patch.Mathlib.CategoryTheory.Action.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.SplitEqualizer
public import Backport.Patch.Mathlib.CategoryTheory.Linear.Basic
public import Backport.Patch.Mathlib.RepresentationTheory.Continuous.Basic


/-!
Mathlib builds continuous cohomology as the homology of the homogeneous cochain complex, whose
terms are the invariants of the iterated coinduced representations `C(G, C(G, …, X.V))`. Over a
compact group `G` and for a representation whose underlying module is discrete, every one of those
function spaces is discrete in the compact-open topology, hence so is every term of the complex and
every subquotient of it. So `continuousCohomology n X` is a *discrete* topological module.

This matters because the topology is part of the statement. The low-degree explicit model presents
`H¹` and `H²` as quotients of subgroups of `G → M` and `G × G → M`; those carry the pointwise
topology, whose quotient is not discrete for an infinite profinite `G` (with trivial `ZMod 2`
coefficients on an infinite product of copies of `ZMod 2`, no finite set of evaluations isolates
the zero character). A comparison between the explicit model and the canonical one must therefore
say in which category it holds, and the results here are what make the canonical side of that
comparison a discrete object.

When the action on `X` is moreover continuous, so that `X` is smooth discrete
(`TauCeti.IsSmoothDiscrete`), every term of the resolution is smooth discrete as well
(`TauCeti.IsSmoothDiscrete.resolutionX`), since coinduction from the trivial subgroup preserves
smoothness over a compact group.

The predicate `TauCeti.ContinuousCohomology.ResolutionVanishesOn X T n F` records that a term
`F` of the resolution `C(G, C(G, …, X))` vanishes on all `n`-tuples of points of a subset `T ⊆ G`,
and `TauCeti.ContinuousCohomology.ResolutionVanishesOn.exists_isOpen` shows that vanishing on a
compact set already holds on an open neighbourhood of it. For an arbitrary compact set that is
all one gets. The vanishing locus is closed
(`TauCeti.ContinuousCohomology.isClosed_setOfPred_resolutionVanishesOn`), so for a Hausdorff
coefficient module vanishing passes to the closure
(`TauCeti.ContinuousCohomology.ResolutionVanishesOn.closure`). When the compact set is the
closure of a subgroup of a profinite `G`, the neighbourhood contains an open subgroup, so the
vanishing holds on an open subgroup containing the subgroup itself, for any subgroup
(`TauCeti.ContinuousCohomology.exists_openSubgroup_le_resolutionMap_subgroupSubtype_eq_zero` in
`ClosedSubgroup.lean`). This is how cohomological statements about a subgroup descend to the open
subgroups containing it.
-/

public section

namespace TauCeti

variable {k G : Type*} [Ring k] [TopologicalSpace k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

section Discrete

variable [CompactSpace G] (X : TopRep k G) [DiscreteTopology X.V] (n : ℕ)

/-- Every term of the coinduced resolution of a discrete representation of a compact group is
discrete: it is an iterated space of continuous maps out of the compact group `G`. -/
instance discreteTopology_resolutionX : DiscreteTopology (TopRep.resolutionX X n).V := by
  induction n with
  | zero => exact ‹DiscreteTopology X.V›
  -- the successor step is `TopRep.coind₁`, whose underlying module is `C(G, -)` by definition
  | succ n ih => exact inferInstanceAs (DiscreteTopology C(G, (TopRep.resolutionX X n).V))

/-- Every term of the homogeneous cochain complex of a discrete representation of a compact group
is discrete. -/
instance discreteTopology_homogeneousCochains :
    DiscreteTopology ((TopRep.homogeneousCochains X).X n) :=
  -- degree `n` of the complex is the invariants of the shifted resolution, an additive subgroup
  -- of a discrete module; the equality holds by definition but is not a syntactic match
  inferInstanceAs (DiscreteTopology (TopRep.invariants (TopRep.resolutionX X (n + 1))))

end Discrete

section Smooth

variable [CompactSpace G] {X : TopRep k G}

attribute [local instance] TopRep.distribMulAction

end Smooth

section Vanishing

namespace ContinuousCohomology

/-! ### Vanishing on a subset

`ResolutionVanishesOn X T n F` says that the iterated map `F : C(G, C(G, …, X))` of degree `n`
vanishes on all `n`-tuples of points of `T`. For a subgroup `S` it is the vanishing of the
restriction of `F` to `S`. -/

section Basic

variable (X : TopRep k G)

variable {X}

end Basic

section Closure

variable {X : TopRep k G}

end Closure

end ContinuousCohomology

end Vanishing

variable [CompactSpace G] (X : TopRep k G) [DiscreteTopology X.V] (n : ℕ) in
/-- The continuous cohomology of a discrete representation of a compact group is discrete.

This is the statement that lets a comparison with an explicit low-degree model be phrased as an
isomorphism in `TopModuleCat k` between discrete objects rather than as an additive isomorphism
after forgetting the topology. -/
instance discreteTopology_continuousCohomology : DiscreteTopology (continuousCohomology n X) :=
  HomologicalComplex.discreteTopology_homology _ n

end TauCeti
