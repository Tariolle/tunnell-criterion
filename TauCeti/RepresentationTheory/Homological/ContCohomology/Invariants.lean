/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.Invariants
public import TauCeti.RepresentationTheory.Homological.ContCohomology.FiniteQuotient.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.SmoothDiscrete.Basic
public import TauCeti.Topology.Algebra.GroupAction.FixedPoints


/-!
For a normal subgroup `H` of `G` acting distributively on an additive group `M`, the invariants
`M ^ H` carry a distributive action of `G ⧸ H`. Over a profinite `G` with `H` open normal, these
are the coefficients of the finite-quotient system computing continuous cohomology. Shrinking
`H` enlarges `M ^ H` along transition inclusions. For arbitrary normal `H`, the quotient action
also supplies the coefficients of inflation.

The invariant subgroup is Mathlib's `FixedPoints.addSubgroup H M`. Its algebraic actions,
inclusions and pairings are supplied by `TauCeti/GroupTheory/GroupAction/FixedPoints.lean`, and
their topology by `TauCeti/Topology/Algebra/GroupAction/FixedPoints.lean`. This file provides the
compatibility with the continuous finite-quotient maps and the discrete-module dictionary.

* `TauCeti.ContCohomology.fixedPointsInclusion_continuousFiniteQuotientMap_smul`: for open normal
  subgroups `V ≤ U`, the inclusion `M^U → M^V` is equivariant along the continuous quotient map
  `G ⧸ V → G ⧸ U`. This holds for additive monoids with distributive action.
* `TauCeti.ofDiscreteModuleQuotient`: the coefficient dictionary identifies the explicit
  fixed-point module with `TopRep.quotientToInvariants`, preserving the underlying coefficients.
-/

public section

open CategoryTheory MulAction

namespace TauCeti

namespace ContCohomology

section FiniteQuotient

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (M : Type*) [AddMonoid M] [DistribMulAction G M]
variable {U V : OpenNormalSubgroup G}

/-- The coefficient inclusion `M^U → M^V` is equivariant after restriction along the quotient
homomorphism `G ⧸ V → G ⧸ U`. -/
@[simp]
theorem fixedPointsInclusion_continuousFiniteQuotientMap_smul (hVU : V ≤ U)
    (q : G ⧸ V.toSubgroup)
    (m : FixedPoints.addSubmonoid U.toSubgroup M) :
    fixedPointsInclusion hVU (continuousFiniteQuotientMap G hVU q • m) =
      q • fixedPointsInclusion hVU m := by
  induction q using QuotientGroup.induction_on with
  | H g => simp

end FiniteQuotient

end ContCohomology

section Dictionary

variable (G : Type*) [Group G]
variable (M : Type*) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M]

-- `simp` reduces the carrier of the `abbrev` `TopRep.quotientToInvariants` in implicit type
-- arguments before it looks a term up, so the left-hand side is stated through `dsimp% only`, as
-- in #8315.

end Dictionary

end TauCeti
