/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Continuous.TopRep
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.RepresentationTheory.Continuous.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import Mathlib.Dynamics.FixedPoints.Topology
public import Backport.Patch.Mathlib.CategoryTheory.Action.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Linear.Basic
public import Backport.Patch.Mathlib.Data.EReal.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Backport.Patch.Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Backport.Patch.Mathlib.RepresentationTheory.Continuous.Basic


/-!
The invariants functor is right adjoint to the trivial-action functor, the topological
counterpart of Mathlib's `Rep.invariantsAdjunction`.

For a continuous representation `π` of a group `G` on `V` and a normal subgroup `S ≤ G`, the
invariants of the restricted representation `π|_S` form a `G`-stable submodule of `V`, and the
action of `G` on it factors through `G ⧸ S`. This file builds that `G ⧸ S`-representation, both in
the unbundled language and in the category `TopRep`, together with the inclusion of the invariants
back into the ambient object.

It also provides the elementary continuous linear equivalence between an additive subgroup of a
topological additive group and the invariants of a continuous representation when their underlying
elements agree. This coefficient-level identification is independent of the quotient-representation
construction.

These are the continuous counterparts of Mathlib's `Representation.toInvariants`,
`Representation.quotientToInvariants`, `Representation.quotientToInvariants_lift` and
`Rep.quotientToInvariantsFunctor`. They are the coefficient half of inflation: the compatible pair
inducing `Hⁿ(G ⧸ S, Xˢ) ⟶ Hⁿ(G, X)` on continuous cohomology consists of the quotient
homomorphism `G → G ⧸ S` together with the inclusion `Xˢ ↪ X`.

* `AddSubgroup.continuousLinearEquivInvariants`: an additive subgroup is continuously linearly
  equivalent to a representation's invariants when membership agrees.
* `ContRepresentation.toInvariants`: the representation of `G` on the invariants of `π|_S`.
* `ContRepresentation.quotientToInvariants`: the representation of `G ⧸ S` on the
  invariants of `π|_S`.
* `TopRep.trivialFunctor`: the trivial-action functor from topological modules.
* `TopRep.invariantsAdjunction`: the adjunction between trivial actions and invariant vectors.
* `TopRep.quotientToInvariants`: the same construction in the category `TopRep`.
* `TopRep.quotientToInvariantsι`: the inclusion of the invariants into the ambient object,
  as a morphism of `G`-objects.
* `TopRep.quotientToInvariantsFunctor`: the functor `X ↦ Xˢ`.

* `ContRepresentation.isClosed_invariants`: the invariants of a representation on a Hausdorff
  space are closed, hence complete in a complete ambient space.
* `TopRep.invariantsFunctor_map`, `TopRep.invariantsFunctor_map_hom`: taking invariants restricts a
  morphism to invariant vectors, as a bundled morphism and as a continuous linear map.
* `ContRepresentation.apply_mem_invariants_restrict`: the invariants of `π|_S` are a
  `G`-stable submodule when `S` is normal.
* `ContRepresentation.invariants_restrict_bot`,
  `ContRepresentation.invariants_restrict_top`: the two degenerate subgroups.
* `TopRep.quotientToInvariantsMap_comp_quotientToInvariantsι`: naturality of the inclusion of the
  invariants.
* `TopRep.isIso_invariantsResMap_quotientToInvariantsι`: taking quotient invariants and then
  invariants under the quotient recovers the original invariants.

These declarations live in the root `AddSubgroup`, `ContRepresentation` and `TopRep` namespaces,
rather than under `TauCeti`, so that dot notation on the Mathlib types they extend elaborates.
-/

public section

open _root_.ContRepresentation

open CategoryTheory

namespace AddSubgroup

variable {G M : Type*} [Monoid G] [AddCommGroup M] [TopologicalSpace M]
  [IsTopologicalAddGroup M]

/-- An additive subgroup of a topological additive group is continuously linearly equivalent to the
invariants of a continuous representation when they have the same underlying elements. -/
def continuousLinearEquivInvariants (S : AddSubgroup M) (pi : ContRepresentation ℤ G M)
    (h : ∀ m, m ∈ pi.invariants ↔ m ∈ S) : S ≃L[ℤ] pi.invariants :=
  ContinuousLinearEquiv.ofEq S.toIntSubmodule pi.invariants
    (SetLike.ext fun m ↦ (h m).symm)

@[simp]
theorem continuousLinearEquivInvariants_val (S : AddSubgroup M)
    (pi : ContRepresentation ℤ G M) (h : ∀ m, m ∈ pi.invariants ↔ m ∈ S) (m : S) :
    (S.continuousLinearEquivInvariants pi h m).val = m.val :=
  (rfl)

end AddSubgroup

namespace ContRepresentation

section Closed

variable {R G V : Type*} [Ring R] [Monoid G] [AddCommGroup V] [Module R V]

end Closed

variable {R G V : Type*} [Ring R] [Group G] [AddCommGroup V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [Module R V]
  (π : ContRepresentation R G V) (S : Subgroup G) [S.Normal]

-- Not `@[simp]`: `simp` already normalizes the left-hand side to the right-hand side through
-- `mem_invariants`, `restrict_apply_apply` and `Subtype.forall`, so the attribute would make this
-- a `simpNF` violation. This is the `rw`-usable form of that normalization.

-- Not `@[simp]`: `toInvariants` is reducible, so `simp` already reaches this statement through
-- `coe_subrepresentation_apply`.

-- Not `@[simp]`: `simp` already reaches this statement through `quotientToInvariants_mk` and
-- `coe_subrepresentation_apply`.

end ContRepresentation

namespace TopRep

open ContRepresentation

noncomputable section

universe u v w

variable (R : Type u) [Ring R] [TopologicalSpace R]

variable (G : Type v) [Group G]

end

variable {R : Type*} [Ring R] [TopologicalSpace R] {G : Type*} [Group G]

-- Not a simp lemma: the generic ConcreteCategory.hom_ofHom already proves this equation, so
-- adding the attribute would violate simpNF. Instantiate this projection equation explicitly
-- in simp only when the reducible invariants functor has already been simplified in the goal.

variable (X : TopRep R G) (S : Subgroup G) [S.Normal]

-- Exposed: the `rfl`-proof of `quotientToInvariantsι_apply` below reads off the underlying map.

-- `simp` reduces the carriers of the `abbrev`s `TopRep.quotientToInvariants` and `TopRep.res`, and
-- the `abbrev` functor `TopRep.resFunctor`, in implicit type arguments before it looks a term up,
-- so the `simp` lemmas below state their left-hand sides through `dsimp% only`.

-- Exposed: the `rfl`-proof of `coe_quotientToInvariantsMap_apply` below reads off the underlying
-- map, and `quotientToInvariantsMap_id` and `_comp` are proved by `ext`.

-- The two nested `codRestrict`s above change only the proofs of membership in the nested invariant
-- submodules, not the underlying vector.

-- Likewise, `invariantsResMap` applied to the inclusion of `S`-invariants retains the vector and
-- only repackages its invariance proof.

-- Exposed: the generated `@[simps]` field lemmas are `rfl`-proofs about this body.

end TopRep
