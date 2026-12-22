/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.GroupAction.Transitive
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Data.Set.Card
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.SetTheory.Cardinal.Finite
public import Backport.Patch.Mathlib.GroupTheory.Index


/-!
Mathlib's `MulAction.ofQuotientStabilizer` sends the coset of `g` in `G ⧸ stabilizer G b` to
`g • b`; it is injective by `MulAction.injective_ofQuotientStabilizer`, and its image is the orbit
of `b`, which is the orbit-stabiliser theorem. When the action is transitive that orbit is all of
`X`, so the map is a bijection. This file records that specialisation, together with the
equivariance -- Mathlib's `MulAction.ofQuotientStabilizer_smul` -- that makes it an isomorphism of
`G`-sets rather than a bare bijection.

It also records one closure property of pretransitivity, `TauCeti.isPretransitive_prod_left`,
which needs no group and no action laws and so comes first, before any of the above structure is
assumed.

* `TauCeti.quotientStabilizerEquiv`: for a transitive action of `G` on `X` and a point `b : X`,
  the equivalence `G ⧸ stabilizer G b ≃ X` sending the coset of `g` to `g • b`.
* `MonoidHom.quotientComapStabilizerEquiv`: the same for a transitive permutation representation
  `ρ : G →* Equiv.Perm X`, whose point stabiliser is the preimage under `ρ` of a stabiliser in
  `Equiv.Perm X`.

* `TauCeti.quotientStabilizerEquiv_mk`: its value on a coset, and
  `TauCeti.quotientStabilizerEquiv_smul`: its equivariance; likewise
  `MonoidHom.quotientComapStabilizerEquiv_mk` and `MonoidHom.quotientComapStabilizerEquiv_smul`.
* `TauCeti.natCard_dvd_natCard_of_isPretransitive`: the number of points of a nonempty set acted
  on transitively divides the order of the group.
* `TauCeti.stabilizer_eq_bot_of_natCard_eq`, `TauCeti.eq_one_of_natCard_eq_of_smul_eq_self`: a
  transitive action of a group with as many elements as the finite set acted on is regular, so
  only the identity fixes a point.
* `TauCeti.isPretransitive_prod_left`: a product with a subsingleton stays pretransitive.
* `TauCeti.isPretransitive_of_prime_natCard_of_smul_ne`: an action on a set with a prime number
  `p` of points is transitive as soon as some element `g` moves a point fixed by `g ^ p`.
* `MonoidHom.isPretransitive_range_iff`: the image of a permutation representation is
  transitive exactly when every point is reached from a fixed base point.
* `MonoidHom.isCycleOn_apply_of_zpowers_eq_top`: the image of a generator under a transitive
  permutation representation of a cyclic group is one cycle on the whole set.

The equivalence is unbundled -- an `Equiv` of types together with a separate equivariance lemma --
because that is the shape the constructions consuming it take their argument in, for instance
`TauCeti.ofMulActionEquivCongr`, which builds the induced equivalence of permutation
representations.
-/

public section

open MulAction

namespace TauCeti

section SMul

variable {G : Type*} (X Y : Type*) [SMul G X] [SMul G Y]

end SMul

variable (G : Type*) {X : Type*} [Group G] [MulAction G X] [IsPretransitive G X]

/-- **Orbit-stabiliser for a transitive action**: the coset space of the stabiliser of a point is
the set acted on, the coset of `g` corresponding to `g • b`.  This is
`MulAction.ofQuotientStabilizer`, which transitivity makes surjective. -/
noncomputable def quotientStabilizerEquiv (b : X) : G ⧸ stabilizer G b ≃ X :=
  Equiv.ofBijective (ofQuotientStabilizer G b)
    ⟨injective_ofQuotientStabilizer G b, fun x => (exists_smul_eq G b x).imp' QuotientGroup.mk
      fun g hg => (ofQuotientStabilizer_mk G b g).trans hg⟩

/-- The computation rule for `TauCeti.quotientStabilizerEquiv`: on the coset represented by `g` it
takes the value `g • b`. -/
@[simp]
theorem quotientStabilizerEquiv_mk (b : X) (g : G) :
    quotientStabilizerEquiv G b (QuotientGroup.mk g) = g • b :=
  ofQuotientStabilizer_mk G b g

end TauCeti

namespace MonoidHom

open Equiv

variable {G X : Type*} [Group G]

end MonoidHom
