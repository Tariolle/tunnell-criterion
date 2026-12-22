/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Algebra.Pointwise.Stabilizer
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import Mathlib.GroupTheory.Coset.Card
import Backport.Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.GroupTheory.QuotientGroup.Defs
import TauCeti.GroupTheory.QuotientGroup.Basic
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.LinearAlgebra.Pi
public import Backport.Patch.Mathlib.RingTheory.Ideal.Maps


/-!
A homomorphism of acting groups compatible at a point restricts to a homomorphism of its
stabilizers. This restriction has the original kernel inside the source stabilizer, and is
surjective when the original homomorphism is. A subgroup inclusion restricts to an injective
map on point stabilizers, so the smaller stabilizer order divides the larger one.

A count defined through a point stabiliser is useful only alongside the rules for moving it.
Three such rules are recorded here, all consequences of Mathlib machinery rather than new
mathematics, and all stated for `Nat.card` because that is the form a numerical invariant of
an orbit is wanted in. The first of them is what lets the count descend to the orbit space, so
that descent is recorded here as well, as the definition `cardStabilizerOnOrbit`.

*Along an orbit* the stabiliser order does not change: related points have conjugate
stabilisers, by `MulAction.stabilizerEquivStabilizerOfOrbitRel`.

*Along an equivariant injection* it does not change either: a map `α → β` carrying the action of
`G` to that of `H` along a group isomorphism `G ≃* H`, and separating the point from its
translates, identifies the stabilisers. So when the map is an equivalence, the equivalence of
orbit spaces it induces, `TauCeti.MulAction.orbitRelQuotientCongr`, preserves
`cardStabilizerOnOrbit`, and so does the splitting `TauCeti.MulAction.orbitRelQuotientSumEquiv` of
the orbit space of an action on a sum `α ⊕ β`. These are what move a weighted count of orbits from
one action to another.

*Along a surjection* it divides: if `f : G →* H` is onto and the two actions agree at the point
in question, then the `G`-order of that point's stabiliser is `Nat.card f.ker` times its
`H`-order. Taking `f` to be a quotient map gives the projective case, where the divisor is the
subgroup quotiented out.

Over a single point the stabiliser also counts the group elements carrying a base point into a
subset of its orbit: each target point is reached by exactly one coset of the stabiliser.

A set is stabilized by a group element exactly when the element and its inverse both map the set
into itself; this is how stabilizers of sets are compared with monoids of maps preserving a set.

A subgroup `T` normalized by the stabilizer of a point `a` has a well-defined conjugate at each
point of the orbit of `a`: the conjugate `g T g⁻¹` depends only on `g • a`. This is how a family of
subgroups indexed by the points of a transitive action is built from one subgroup.

Finally, a group of prime order acting on its own finite subsets by translation has trivial
stabilisers away from the two fixed points `∅` and `univ`: a stabiliser is a subgroup, so it is
trivial or everything, and a subset fixed by every translation is empty or everything.

A point stabiliser of a permutation representation `ρ : G →* Equiv.Perm α` is a subgroup of the
source, namely the comap of the stabiliser in `Equiv.Perm α`. The last two results say when that
subgroup is the kernel — so in particular normal — and, for a transitive representation, that
normality of it is equivalent to freeness of the action of the image.

* `MonoidHom.stabilizerMap`: restriction of a compatible homomorphism to point stabilizers,
  with `MonoidHom.stabilizerMap_surjective` and `MonoidHom.ker_stabilizerMap` describing its
  surjectivity and kernel.

* `TauCeti.stabilizer_smul_eq_conj_smul`: the stabilizer of a translated point `g • a` is the
  pointwise conjugate `MulAut.conj g • MulAction.stabilizer G a`.
* `MulAction.conj_smul_stabilizer`: pointwise conjugation of `stabilizer G a` by `g` equals
  `stabilizer G (g • a)`, with `MulAction.mem_normalizer_stabilizer_iff` and
  `MulAction.normalizer_stabilizer_eq_self_iff` characterizing the normalizer and self-normalizing
  property of `stabilizer G a` pointwise along the orbit of `a`.
* `TauCeti.conj_smul_eq_conj_smul_of_smul_eq`: if the stabilizer of `a` normalizes `T`, then the
  conjugate `g T g⁻¹` depends only on `g • a`.
* `TauCeti.mem_stabilizer_set_iff_mapsTo`: an element stabilizes a set if and only if it and its
  inverse map the set into itself.
* `TauCeti.smul_eq_smul_iff_inv_mul_mem_stabilizer`: two group elements carry `x₀` to the same
  point exactly when they differ on the right by an element of the stabilizer of `x₀`.
* `TauCeti.smul_left_inj_of_smul_eq_self_imp`,
  `TauCeti.op_smul_left_inj_of_op_smul_eq_self_imp`: pointwise orbit cancellation from
  trivial stabilizer at a point, for left and right (`Gᵐᵒᵖ`) actions.
* `TauCeti.smul_eq_self_imp_of_smul`,
  `TauCeti.op_smul_eq_self_imp_of_op_smul`: trivial stabilizer is preserved along an orbit, for
  left and right (`Gᵐᵒᵖ`) actions.
* `TauCeti.stabilizer_finset_eq_bot_of_prime_card_of_isPretransitive`: a transitive group of
  prime order acts freely on the nonempty proper finite subsets, with
  `TauCeti.stabilizer_finset_eq_bot_of_prime_card` the case of translation on the group itself.
* `TauCeti.card_stabilizer_of_orbitRel`: the stabiliser order is an invariant of the orbit,
  with `TauCeti.card_stabilizer_smul` the translate-presented corollary.
* `TauCeti.cardStabilizerOnOrbit`: that order as a function on the orbit space, with
  `TauCeti.cardStabilizerOnOrbit_mk` its evaluation lemma, and
  `TauCeti.cardStabilizerOnOrbit_dvd_card`, `TauCeti.cardStabilizerOnOrbit_le_card`: it divides,
  and so for a finite group is at most, the order of the group.
* `TauCeti.natCard_smul_mem_eq_natCard_mul_natCard_stabilizer`: the elements carrying a base point
  into a subset `S` of its orbit number `|S|` times the order of its stabiliser.
* `TauCeti.card_stabilizer_congr`: the stabiliser order is preserved by a map carrying one action
  to another along a group isomorphism, if it separates the point from its translates.
* `TauCeti.cardStabilizerOnOrbit_orbitRelQuotientCongr`: the orbit-space equivalence
  `TauCeti.MulAction.orbitRelQuotientCongr` induced by an equivariant equivalence preserves the
  stabiliser orders.
* `TauCeti.cardStabilizerOnOrbit_orbitRelQuotientSMulEquiv`: so does its instance
  `TauCeti.MulAction.orbitRelQuotientSMulEquiv`, translation between the orbits of conjugate
  subgroups.
* `TauCeti.cardStabilizerOnOrbit_orbitRelQuotientSumEquiv_symm`: the splitting
  `TauCeti.MulAction.orbitRelQuotientSumEquiv` of the orbit space of an action on `α ⊕ β`
  preserves the stabiliser orders.
* `TauCeti.card_stabilizer_eq_card_ker_mul_card_stabilizer`: the stabiliser order divides by
  `Nat.card f.ker` along a surjection `f`, with
  `TauCeti.card_stabilizer_eq_card_subgroup_mul_card_stabilizer_quotient` the quotient-map
  corollary and
  `TauCeti.card_stabilizer_eq_card_subgroupOf_mul_card_stabilizer_map` its relative form, for a
  subgroup mapped into the quotient.
* `TauCeti.card_stabilizer_subgroupOf`: the degenerate case of that surjection, where the map is
  the isomorphism `𝒢.subgroupOf ℋ ≃* 𝒢` and the order is unchanged.
* `TauCeti.card_stabilizer_coset_eq_card_stabilizer_inv_smul`: the class of `g` in `G ⧸ H` has,
  inside `stabilizer G p`, a stabiliser of the same order as `g⁻¹ • p` has inside `H` —
  conjugation by `g` is the bijection.
* `MonoidHom.comap_stabilizer_eq_ker`: the point stabiliser of a permutation representation is
  its kernel as soon as the image has trivial stabiliser at that point, and
  `MonoidHom.normal_comap_stabilizer_iff_isCancelSMul`: for a transitive representation that
  happens exactly when the image acts freely, which is exactly when the point stabiliser is
  normal.
-/

public section

namespace Subgroup

variable {G X : Type*} [Group G] [MulAction G X]
  {Δ Γ : Subgroup G} (h : Δ ≤ Γ) (x : X)

open MulAction

end Subgroup

namespace MonoidHom

variable {G H α : Type*} [Group G] [Group H] [MulAction G α] [MulAction H α]

-- Adapted from the shared stabilizer restriction in
-- https://github.com/TauCetiProject/TauCeti/pull/20774/commits/453aea4ba653d79832226b40eacc05787333934e

end MonoidHom

namespace TauCeti

variable {G α : Type*} [Group G] [MulAction G α]

end TauCeti

namespace MulAction

variable {G α : Type*} [Group G] [MulAction G α]

end MulAction

namespace TauCeti

variable {G α : Type*} [Group G] [MulAction G α]

/-- **The order of a stabiliser is constant along an orbit**: points related by the orbit
relation have conjugate stabilisers, hence stabilisers of equal cardinality.

This is what lets a count defined through a point stabiliser — the order `e_P` of an elliptic
point of a Fuchsian group, say — be read as an invariant of the orbit. It holds with no
finiteness hypothesis: for an infinite stabiliser both sides are `0`, by `Nat.card`'s
convention. -/
theorem card_stabilizer_of_orbitRel {a b : α} (h : MulAction.orbitRel G α a b) :
    Nat.card (MulAction.stabilizer G a) = Nat.card (MulAction.stabilizer G b) :=
  Nat.card_congr (MulAction.stabilizerEquivStabilizerOfOrbitRel h).toEquiv

/-- **The stabiliser order as a function on the orbit space.** `card_stabilizer_of_orbitRel`
says the order is constant along an orbit, so it descends to `MulAction.orbitRel.Quotient G α`,
which is the form wanted when the count is summed over orbits rather than over points.

Note this counts the stabiliser in `G` itself. When the action is not faithful the kernel sits
inside every stabiliser and inflates each value by `Nat.card` of it — so for a group acting
through a quotient, this is the order upstairs, not the order of the group that acts
effectively. `card_stabilizer_eq_card_subgroup_mul_card_stabilizer_quotient` is the conversion
between the two. -/
noncomputable def cardStabilizerOnOrbit (q : MulAction.orbitRel.Quotient G α) : ℕ :=
  Quotient.liftOn' q (fun a ↦ Nat.card (MulAction.stabilizer G a))
    fun _ _ h ↦ card_stabilizer_of_orbitRel h

/-- Evaluating `cardStabilizerOnOrbit` on the orbit of `a` recovers the stabiliser order at
`a`. -/
@[simp]
theorem cardStabilizerOnOrbit_mk (a : α) :
    cardStabilizerOnOrbit (Quotient.mk'' a : MulAction.orbitRel.Quotient G α) =
      Nat.card (MulAction.stabilizer G a) := by
  unfold cardStabilizerOnOrbit
  rfl

section Congr

variable {H β : Type*} [Group H] [MulAction H β]

/-- **Stabiliser orders are preserved by an equivariant injection**: if `f : α → β` carries the
`G`-action at `a` to the `H`-action along a group isomorphism `φ : G ≃* H`, and separates `a`
from its translates, then `φ` maps the stabiliser of `a` onto that of `f a`, so the two have the
same order.

Both hypotheses are asked for only at `a`, as that is all the count needs: a caller holding an
equivariant injective `f` supplies `fun g ↦ hφ g a` and `fun _ h ↦ hf h`. -/
theorem card_stabilizer_congr (φ : G ≃* H) {f : α → β} (a : α)
    (hφ : ∀ g : G, f (g • a) = φ g • f a) (hf : ∀ g : G, f (g • a) = f a → g • a = a) :
    Nat.card (MulAction.stabilizer H (f a)) = Nat.card (MulAction.stabilizer G a) :=
  Nat.card_congr (φ.toEquiv.subtypeEquiv fun g ↦ by
    simpa [← hφ] using ⟨congrArg f, hf g⟩).symm

end Congr

section Sum

variable {β : Type*} [MulAction G β]

/-- `MulAction.orbitRelQuotientSumEquiv` preserves the stabiliser order of an orbit: the orbit it
sends to `Sum.inl q` or to `Sum.inr q` has the stabiliser order of `q`. -/
@[simp]
theorem cardStabilizerOnOrbit_orbitRelQuotientSumEquiv_symm
    (s : MulAction.orbitRel.Quotient G α ⊕ MulAction.orbitRel.Quotient G β) :
    cardStabilizerOnOrbit (MulAction.orbitRelQuotientSumEquiv.symm s) =
      s.elim cardStabilizerOnOrbit cardStabilizerOnOrbit := by
  rcases s with (q | q) <;> induction q using Quotient.inductionOn' <;>
    simp only [MulAction.orbitRelQuotientSumEquiv_symm_inl_mk,
      MulAction.orbitRelQuotientSumEquiv_symm_inr_mk, cardStabilizerOnOrbit_mk, Sum.elim_inl,
      Sum.elim_inr] <;>
    exact card_stabilizer_congr (.refl G) _ (by simp) (by simp)

end Sum

section PrimeCard

open scoped Pointwise

end PrimeCard

end TauCeti

namespace MonoidHom

open Equiv

variable {G α : Type*} [Group G]

end MonoidHom

end
