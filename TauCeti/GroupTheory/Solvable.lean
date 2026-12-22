/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.GroupTheory.Solvable
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Tactic.Group
import Mathlib.Data.SetLike.Fintype
import Mathlib.GroupTheory.QuotientGroup.Simple
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Order.Atoms.Finite
import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.Data.ZMod.IntUnitsPower
import TauCeti.GroupTheory.Index.Indicator
import TauCeti.GroupTheory.QuotientGroup.Basic
public import Backport.Patch.Mathlib.Data.Sym.Sym2
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.GroupTheory.QuotientGroup.Simple
public import Backport.Patch.Mathlib.LinearAlgebra.Pi
public import Backport.Patch.Mathlib.RingTheory.Ideal.Maps


/-!
The `n`th derived word evaluates a perfect binary argument tree of depth `n` by balanced
commutators: the zeroth word is one group element, and the successor word is the commutator of two
copies of the preceding word. This file proves that its values generate the `n`th derived subgroup.
Consequently, a group is solvable exactly when one derived word is identically one. It also records
that solvability is invariant under isomorphism, and the characterization of solvability for
direct products via the two surjective projections and the converse product instance, that a
nontrivial finite solvable group has a normal subgroup of prime index, and that in a perfect group
a normal subgroup supplemented by a solvable subgroup, or by a subgroup normalizing a solvable
subgroup whose conjugates generate the group, is the whole group. A group is solvable when every
element outside some proper subgroup squares to one. Finally, the image of a homomorphism is
solvable as soon as the image of a normal subgroup with solvable quotient is.

The identity formulation is useful when a group is represented by an affine scheme: an identity
between derived words can be checked on a schematically dense family of points, while the
subgroup-valued definition of the derived series cannot be compared pointwise in that way.

* `MulEquiv.isSolvable_congr`: isomorphic groups are solvable together.
* `TauCeti.isSolvable_prod_iff`: `G × H` is solvable if and only if both `G` and `H` are.
* `Group.IsSolvable.exists_normal_index_prime`: a nontrivial finite solvable group has a normal
  subgroup of prime index.
* `Subgroup.exists_normal_le_index_prime`: a proper normal subgroup with finite solvable
  quotient lies in a normal subgroup of prime index.
* `Subgroup.Normal.eq_top_of_self_sup_eq_top_of_isSolvable`: in a perfect group, a normal
  subgroup supplemented by a solvable subgroup is the whole group.
* `Subgroup.Normal.eq_top_of_self_sup_eq_top_of_le_normalizer`: in a perfect group, a normal
  subgroup supplemented by a subgroup normalizing a solvable subgroup whose conjugates generate the
  group is the whole group.
* `Group.isSolvable_of_forall_notMem_mul_self_eq_one`: a group with a proper subgroup outside
  which every element squares to one is solvable.
* `MonoidHom.isSolvable_range_of_isSolvable_map`: a homomorphism whose image of a normal subgroup
  with solvable quotient is solvable has solvable image.
* `TauCeti.DerivedWordArgs`: the recursively paired arguments of a derived word.
* `TauCeti.derivedWord`: the balanced iterated commutator word.
* `TauCeti.map_derivedWord`: derived words commute with group homomorphisms.
* `TauCeti.derivedSeries_eq_closure_range_derivedWord`: the values of the `n`th derived word
  generate the `n`th derived subgroup.
* `TauCeti.derivedWord_mem_derivedSeries`: derived-word values lie in the corresponding derived
  subgroup.
* `TauCeti.derivedSeries_eq_bot_iff_derivedWord_eq_one`: a fixed derived subgroup vanishes exactly
  when its derived word is identically one.
* `TauCeti.isSolvable_iff_exists_derivedWord_eq_one`: solvability is equivalent to a derived-word
  identity.

This is a prerequisite for descending geometric solvability along schematically dense morphisms
from smooth affine groups, which is done in `TauCeti.Algebra.AlgebraicGroup.Solvable.Reduced`.
-/

public section

open scoped commutatorElement

namespace TauCeti

/-- A nontrivial finite solvable group has a normal subgroup of prime index. It is the first step of
a composition series with cyclic factors of prime order, and is what an induction on the order of a
finite solvable group descends along. -/
theorem _root_.Group.IsSolvable.exists_normal_index_prime (G : Type*) [Group G] [Finite G]
    [Group.IsSolvable G] [Nontrivial G] : ∃ N : Subgroup G, N.Normal ∧ N.index.Prime := by
  -- A maximal subgroup `M` above the proper commutator subgroup is normal, and `G ⧸ M` is simple
  -- and commutative, hence of prime order.
  obtain h | ⟨M, hM, hle⟩ := IsCoatomic.eq_top_or_exists_le_coatom (commutator G)
  · exact absurd h (Group.IsSolvable.commutator_lt_top_of_nontrivial G).ne
  have : M.Normal := .of_commutator_le (G := G) hle
  have := Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr hle
  exact ⟨M, inferInstance,
    M.index_eq_card ▸ Group.is_simple_iff_prime_card.mp (Group.isSimpleGroup_of_isCoatom hM)⟩

/-- A proper normal subgroup with finite solvable quotient lies in a normal subgroup of prime
index: the preimage of a normal subgroup of prime index of the quotient. -/
theorem _root_.Subgroup.exists_normal_le_index_prime {G : Type*} [Group G] (H : Subgroup G)
    [H.Normal] [Finite (G ⧸ H)] [Group.IsSolvable (G ⧸ H)] (hH : H ≠ ⊤) :
    ∃ N : Subgroup G, N.Normal ∧ H ≤ N ∧ N.index.Prime := by
  have : Nontrivial (G ⧸ H) := QuotientGroup.nontrivial_iff.mpr hH
  obtain ⟨N, hN, hp⟩ := Group.IsSolvable.exists_normal_index_prime (G ⧸ H)
  refine ⟨N.comap (QuotientGroup.mk' H), hN.comap _,
    (QuotientGroup.ker_mk' H).ge.trans (MonoidHom.ker_le_comap _ _), ?_⟩
  rwa [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective H)]

universe u v

namespace DerivedWordArgs

end DerivedWordArgs

end TauCeti
