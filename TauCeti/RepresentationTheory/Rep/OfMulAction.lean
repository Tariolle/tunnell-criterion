/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Sum
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.LinearAlgebra.Finsupp.SumProd
public import Mathlib.RepresentationTheory.Rep.Iso
public import Mathlib.RepresentationTheory.Rep.Res
public import TauCeti.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.LinearAlgebra.Basis.SMul
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.RepresentationTheory.Equiv
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import Backport.Patch.Mathlib.CategoryTheory.Action.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.SplitEqualizer
public import Backport.Patch.Mathlib.CategoryTheory.Linear.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.FiniteDimensional.Basic


/-!
`MulActionHom.toRepRes` linearly extends a map equivariant along a monoid homomorphism
to a morphism of permutation representations with restricted target action. It respects
identity and composition. `Rep.ofMulAction_hom_ext` tests morphism equality on basis vectors.

For a monoid `G`, equivariantly equivalent `G`-sets carry equivalent permutation
representations, and the permutation representation on a disjoint union is the product of
the representations on its two pieces.

For a group `G` and a subgroup `H`, the permutation representation `k[G ⧸ H]` interpolates
between the two extremes `H = ⊤` and `H = ⊥`.  This file identifies those extremes: the cosets
of the whole group carry the trivial representation, and the cosets of the trivial subgroup
carry the left regular representation.

Both identifications go through `ofMulActionIsoCongr`, which turns a `G`-equivariant equivalence
of `G`-sets into an isomorphism of the permutation representations they carry.

For a free action of a group `G` on `X`, every point is a unique translate of the chosen
representative of its orbit, so the permutation representation `k[X]` is free over the group
ring, with basis the chosen representatives of the orbits. In particular it is a projective
object of `Rep k G`.

* `TauCeti.ofMulActionIsoCongr`: an equivariant equivalence of `G`-sets induces an isomorphism
  of permutation representations.
* `TauCeti.ofMulActionSumEquiv`: the permutation representation on a disjoint union is the
  product of the permutation representations on the pieces.
* `TauCeti.quotientIsoCongr`: equal subgroups give isomorphic permutation representations.
* `TauCeti.quotientTopIsoTrivial`: `k[G ⧸ ⊤] ≅ k` with the trivial action.
* `TauCeti.quotientBotIsoLeftRegular`: `k[G ⧸ ⊥] ≅ k[G]` with the left regular action.
* `TauCeti.ofMulActionIsoFree`: for a free action, `k[X]` is the free representation on the
  orbits.

* `TauCeti.projective_ofMulAction`: the permutation representation of a free action is
  projective.

The equivalences and isomorphisms come with lemmas reading them and their inverses on basis
elements. For the coset representations, these bases are indexed by `G ⧸ H`.

-/

public section

open CategoryTheory

namespace Rep

end Rep

namespace MulActionHom

universe u v v' v'' w

variable {k : Type u} [Ring k] {G : Type v} {H : Type v'} {K : Type v''}
  [Monoid G] [Monoid H] [Monoid K]
  {X Y Z : Type w} [MulAction G X] [MulAction H Y] [MulAction K Z]
  {φ : G →* H} {ψ : H →* K}

-- Explicit toFun projections let simp evaluate bundled constructors without unfolding the
-- FunLike instance across module boundaries.

end MulActionHom

namespace TauCeti

universe u v w w'

open CategoryTheory

section Congr

variable {G : Type v} [Monoid G]

section Semiring

variable (k : Type u) [Semiring k] {X : Type w} {Y : Type w'} [MulAction G X] [MulAction G Y]

/-- A `G`-equivariant equivalence of `G`-sets induces an equivalence of the permutation
representations on their free modules. -/
noncomputable def ofMulActionEquivCongr (e : X ≃ Y) (he : ∀ (g : G) (x : X), e (g • x) = g • e x) :
    (Representation.ofMulAction k G X).Equiv (Representation.ofMulAction k G Y) :=
  .mk (MonoidAlgebra.mapDomainLinearEquiv k k e) fun _ => by ext; simp [he]

end Semiring

-- Objects of `Rep k G` carry an `AddCommGroup`, so `Rep.ofMulAction k G X` needs `k[X]` to be
-- one; Mathlib declares `Rep.ofMulAction` in its `ring` section for exactly this reason, and
-- everything below is stated in terms of it.  An isomorphism in `Rep k G` also compares two
-- objects of the same category, so here `X` and `Y` share a universe.
variable (k : Type u) [Ring k] {X Y : Type w} [MulAction G X] [MulAction G Y]

/-- A `G`-equivariant equivalence of `G`-sets induces an isomorphism of the permutation
representations they carry. -/
noncomputable def ofMulActionIsoCongr (e : X ≃ Y) (he : ∀ (g : G) (x : X), e (g • x) = g • e x) :
    Rep.ofMulAction k G X ≅ Rep.ofMulAction k G Y :=
  Rep.mkIso (ofMulActionEquivCongr k e he)

-- `simp` reduces the carriers of the `abbrev`s `Rep.ofMulAction`, `Rep.leftRegular` and
-- `Rep.trivial` (e.g. to `k[X]`) in implicit type arguments before it looks a term up, so the
-- `simp` lemmas evaluating this file's isomorphisms on basis elements state their left-hand sides
-- through `dsimp% only`, as in #8315.

end Congr

section Quotient

variable (k : Type u) [Ring k] {G : Type v} [Group G]

-- Not `@[simp]`: `simp` proves it from `quotientIsoCongr_hom_hom_single` and
-- `Subgroup.quotientEquivOfEq_mk`, so simpNF rejects it. The left-hand side is still stated
-- through `dsimp% only`, so that `simp only [this lemma]` fires.

-- Not `@[simp]`, as for `quotientIsoCongr_hom_hom_single_mk`: `simp` first rewrites the left-hand
-- side with `quotientIsoCongr_inv_hom_single`.

-- Not `@[simp]`: `simp` first rewrites the left-hand side with
-- `quotientBotIsoLeftRegular_hom_hom_single`, so simpNF rejects it. The left-hand side is still
-- stated through `dsimp% only`, so that `simp only [this lemma]` fires.

end Quotient

section QuotientTop

-- Mathlib's `Rep.ofMulActionSubsingletonIsoTrivial` compares `Rep.ofMulAction k G H` with
-- `Rep.trivial k G k`, so it needs the `G`-set `H` to live in the universe of `k`; for
-- `H = G ⧸ ⊤` that forces `G` into the universe of `k` as well.
variable (k : Type u) [Ring k] {G : Type u} [Group G]

end QuotientTop

section Free

open _root_.MulAction (orbitRel selfEquivOrbitsQuotientProd)

variable (k : Type u) [CommRing k] {G : Type u} [Group G] (X : Type u) [MulAction G X]
  [IsCancelSMul G X]

end Free

section Cardinality

variable (k : Type u) [Semiring k] [StrongRankCondition k] {G : Type v} [Monoid G]
  {X Y : Type w} [MulAction G X] [MulAction G Y]

end Cardinality

end TauCeti
