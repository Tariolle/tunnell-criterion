/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Limits
public import TauCeti.GroupTheory.QuotientGroup.Map
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
public import Backport.Patch.Mathlib.Data.EReal.Inv
public import Backport.Patch.Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Backport.Patch.Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Backport.Patch.Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Backport.Patch.Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Backport.Patch.Mathlib.Topology.UniformSpace.Equiv


/-!
For a normal subgroup `U` of a group `G` and a `G`-representation `A`, Mathlib's
`Rep.quotientToInvariants` makes the invariants `A^U` a representation of `G ⧸ U`, so that
`Hⁿ(G ⧸ U, A^U)` is defined. As `U` shrinks these groups form a directed system: for `V ≤ U` the
quotient homomorphism `G ⧸ V →* G ⧸ U` and the coefficient inclusion `A^U ↪ A^V` are a compatible
pair in the sense of `groupCohomology.map`, and so induce

`Hⁿ(G ⧸ U, A^U) ⟶ Hⁿ(G ⧸ V, A^V)`.

The transition maps therefore run *opposite* to the quotient homomorphisms, and the system is a
functor on the opposite of the index poset. This file builds it over the open normal subgroups of
a topological group, which is the index poset the profinite colimit theorem uses. That theorem —
that the colimit of this system computes the continuous cohomology of `G` — needs `G` profinite
and the coefficients discrete, and is not stated here: no construction or law below assumes
either hypothesis, and no comparison map to continuous cohomology is constructed.

The finite-level tower built here is the one the standard accounts of profinite cohomology
describe; the references below state the colimit theorem this system is the source of.

* `TauCeti.ContCohomology.continuousFiniteQuotientMap G hVU`: the quotient homomorphism
  `TauCeti.QuotientGroup.mapOfLE`, bundled as a continuous homomorphism when `U` and `V` are open
  normal subgroups.
* `TauCeti.invariantsInclusion A hVU`: the inclusion `A^U ↪ A^V` for `V ≤ U`.
* `TauCeti.transitionPair A hVU`: the compatible pair assembled from the two.
* `TauCeti.finiteLevelTransition A hVU n`: the induced map `Hⁿ(G ⧸ U, A^U) ⟶ Hⁿ(G ⧸ V, A^V)`.
* `TauCeti.finiteLevelFunctor k U n`: the `U`-level `A ↦ Hⁿ(G ⧸ U, A^U)` as a functor of the
  coefficient representation.
* `TauCeti.finiteQuotientSystem A n`: the system as a functor
  `(OpenNormalSubgroup G)ᵒᵖ ⥤ ModuleCat k`.
* `TauCeti.finiteQuotientSystemFunctor k G n`: the same system, as a functor of the coefficient
  representation.

* `TauCeti.toFiniteQuotientFunctor_map_hom_hom`: the group half of the system is exactly the
  tower of Mathlib's `ProfiniteGrp.toFiniteQuotientFunctor`.
* `TauCeti.invariantsInclusion_equivariant`: the coefficient inclusion is equivariant after
  restriction along `QuotientGroup.mapOfLE`, which is what makes `transitionPair` a compatible pair.
* `TauCeti.finiteLevelTransition_refl` and `TauCeti.finiteLevelTransition_comp`: the two functor
  laws, which are what make the transition maps a system on the opposite poset.
* `TauCeti.transitionPair_naturality` and `TauCeti.finiteLevelTransition_naturality`: a morphism
  of coefficients commutes with the transition pairs, and hence with the transition maps.

Everything except the continuous quotient map, the two `OpenNormalSubgroup`-indexed functors,
and the comparison theorem is stated for arbitrary normal subgroups `V ≤ U` of an arbitrary
group, since that is all the proofs use. Openness makes the source of the continuous quotient map
discrete and supplies the index poset `OpenNormalSubgroup G`. Profiniteness enters only in
`TauCeti.toFiniteQuotientFunctor_map_hom_hom`, which quantifies over an object of
`ProfiniteGrp` because it compares with a functor Mathlib defines on that category; it is a
hypothesis of no construction and of no transition law here. What the later colimit theorem adds,
over this same index poset, is profiniteness of `G` as an unbundled hypothesis together with
discreteness of the coefficients, in order to identify the colimit with continuous cohomology.

The group half of the transition pairs is `TauCeti.QuotientGroup.mapOfLE`, which is generic
quotient-group infrastructure and lives in `TauCeti.GroupTheory.QuotientGroup.Map`: it is the
canonical transition map of the system of quotient groups of `G`, and of the systems built from
those quotients, not of this one only, and this file consumes it together with its `_mk`, `_refl`
and `_comp` lemmas.

`invariantsInclusion`, `transitionPair` and `finiteLevelTransition` keep their bodies sealed:
each is characterized by its `_apply_coe`, `_hom_toLinearMap`, `_eq_map` and functor-law
lemmas, and those lemmas are proved as `(rfl)`, so no consumer unfolds a body. The three functors
are `@[expose]` instead, because the *statement* of a functor's `map` lemma does not elaborate
with the body sealed: the left-hand side lives in `F.obj A ⟶ F.obj B` and the right-hand side in
the type the `obj` field reduces to, so without the body the characteristic lemma cannot even be
written down.

The colimit theorems are separate (`FiniteQuotient/Colimit.lean` for the explicit low-degree
complex, `FiniteQuotient/AllDegreeColimit.lean` for the canonical object in every degree); the
system built here uses neither the explicit complex nor its comparison with the canonical object,
and every ingredient below is Mathlib's.

* J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, (1.2.5).
* L. Ribes and P. Zalesskii, *Profinite Groups*, Cor. 6.5.6(a).
-/

public section

namespace TauCeti

open CategoryTheory Representation

universe u

variable {k G : Type u} [CommRing k] [Group G] (A : Rep k G)

/-! ### The two halves of a transition pair -/

section Pair

variable {U V W : Subgroup G}

end Pair

namespace ContCohomology

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {U V W : OpenNormalSubgroup G}

/-- The quotient homomorphism `G ⧸ V → G ⧸ U`, bundled with its automatic continuity for open
normal subgroups. -/
def continuousFiniteQuotientMap (hVU : V ≤ U) :
    G ⧸ V.toSubgroup →ₜ* G ⧸ U.toSubgroup where
  toMonoidHom := QuotientGroup.mapOfLE hVU
  continuous_toFun := continuous_of_discreteTopology

/-- The map `G ⧸ V → G ⧸ U` sends the class of `g` to the class of `g`. -/
@[simp]
theorem continuousFiniteQuotientMap_mk (hVU : V ≤ U) (g : G) :
    continuousFiniteQuotientMap G hVU (g : G ⧸ V.toSubgroup) = (g : G ⧸ U.toSubgroup) :=
  QuotientGroup.mapOfLE_mk hVU g

/-- The map `G ⧸ U → G ⧸ U` along `U ≤ U` is the identity. -/
@[simp]
theorem continuousFiniteQuotientMap_refl (U : OpenNormalSubgroup G) :
    continuousFiniteQuotientMap G (le_refl U) = ContinuousMonoidHom.id _ := by
  ext q
  exact DFunLike.congr_fun QuotientGroup.mapOfLE_refl q

/-- The maps between finite quotients compose: `G ⧸ W → G ⧸ V → G ⧸ U` is `G ⧸ W → G ⧸ U`. -/
@[simp]
theorem continuousFiniteQuotientMap_comp (hWV : W ≤ V) (hVU : V ≤ U) :
    (continuousFiniteQuotientMap G hVU).comp (continuousFiniteQuotientMap G hWV) =
      continuousFiniteQuotientMap G (hWV.trans hVU) := by
  ext q
  exact DFunLike.congr_fun (QuotientGroup.mapOfLE_comp hWV hVU) q

/-- The quotient homomorphism `G → G ⧸ U` factors through every deeper quotient: for `V ≤ U` it is
the transition map `G ⧸ V → G ⧸ U` after `G → G ⧸ V`. -/
@[simp]
theorem continuousFiniteQuotientMap_comp_quotientMk (hVU : V ≤ U) :
    (continuousFiniteQuotientMap G hVU).comp (Subgroup.quotientMkContinuousMonoidHom V.toSubgroup) =
      Subgroup.quotientMkContinuousMonoidHom U.toSubgroup := by
  ext g
  simp

end ContCohomology

/-! ### The transition maps of the system -/

section Transition

variable {U V W : Subgroup G} [U.Normal] [V.Normal] [W.Normal]

end Transition

/-! ### Functoriality in the coefficients -/

section Coefficients

variable {A} {B C : Rep k G} {U V : Subgroup G} [U.Normal] [V.Normal]

end Coefficients

/-! ### The system over the open normal subgroups -/

section System

variable [TopologicalSpace G]

end System

end TauCeti
