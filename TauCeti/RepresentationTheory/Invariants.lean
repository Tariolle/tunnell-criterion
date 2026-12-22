/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.Algebra.Category.ModuleCat.Free
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.RepresentationTheory.Rep.Iso
import Mathlib.Algebra.Exact.Basic
import Mathlib.RepresentationTheory.Semisimple
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import TauCeti.RepresentationTheory.Subrepresentation
import Mathlib.RingTheory.SimpleModule.Rank
import Mathlib.RepresentationTheory.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.GroupTheory.Finiteness
import Mathlib.RepresentationTheory.Stabilizer
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.CategoryTheory.Skeletal
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.CategoryTheory.Preadditive.Opposite
import Mathlib.RingTheory.Finiteness.Small
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Rep.Res
public import Backport.Patch.Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
public import Backport.Patch.Mathlib.CategoryTheory.RestrictedYoneda
public import Backport.Patch.Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Backport.Patch.Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Backport.Patch.Mathlib.RepresentationTheory.Invariants


/-!
Mathlib names the group sum `∑ g, ρ g` of a finite-group representation `Representation.norm`,
builds the averaging projection `Representation.averageMap` separately out of the group-algebra
element `GroupAlgebra.average`, and records that the latter projects onto the invariants
(`Representation.isProj_averageMap`). What it does not record is how the two operators relate.
The group sum is the shape a symmetrization operator actually takes at a use site, where the
normalizing factor `⅟(#G)` is usually left implicit, and reinstating it by hand is the step that
gets rewritten.

This file supplies the bridge. Unfolding the group algebra once identifies `averageMap` with
`norm` scaled by `⅟(#G)`, and since scaling by a unit changes no image, `norm` has the same range
as the projection: the invariants.

There is a different integral reason for the norm to map onto the invariants. The norm does so on
the regular representation over any commutative ring, hence on every projective group-algebra
module by passage to a free module and a direct summand. As a consequence, taking invariants
preserves a surjection onto a projective representation. This exactness property is the input
needed to lift modular invariant vectors to an integral projective lattice.

The file also records the companion description of the invariants available when `G` is cyclic.
Invariance is a condition on every group element, but a vector fixed by a generator is fixed by all
of its powers, so testing a single generator `g` suffices and the invariants are cut out by the one
linear map `ρ(g) - 1`. Mathlib states this elementwise, in
`Representation.mem_invariants_iff_of_forall_mem_zpowers`; the submodule-level equality with
`ker (ρ(g) - 1)` is the form used to present the (co)homology of a finite cyclic group as a
subquotient of `M`, where each group is the homology of `ρ(g) - 1` and the norm in one order or
the other. More generally, a vector is invariant as soon as it is fixed by each element of a
generating set of `G`.

Finally, a nontrivial irreducible representation has no nonzero invariant vector. This is what makes
the Haar integral of a nontrivial irreducible character vanish. A dimension-based corollary handles
the common case where nontriviality follows from the dimension being other than one.

Taking invariants under a normal subgroup `S`, Mathlib's `Rep.quotientToInvariantsFunctor`, is an
additive functor from representations of `G` to representations of `G ⧸ S`.

When `G` is finite and `#G` is invertible in the commutative ring `k`, an invariant vector lifts
along any surjection: average an arbitrary preimage. Taking invariants is then an exact functor
`Rep k G ⥤ ModuleCat k`. It preserves finite limits as a right adjoint, and epimorphisms,
homology and finite colimits by averaging; in particular it preserves short exact sequences and
quasi-isomorphisms of complexes of representations. Invertibility of `#G` is also necessary:
invariants preserve epimorphisms exactly when `#G` is a unit, as the augmentation `k[G] ⟶ k`
shows, since an invariant of `k[G]` has constant coefficients. Over `ZMod 2` and a group of order
two, the augmentation is onto while its restriction to invariants is zero. Without any
hypothesis on `#G`, invariants of a finitely generated group, in particular of a finite group,
commute with filtered colimits: invariance is tested on a finite generating set, and finitely
many equations `g • v = v` that hold in a filtered colimit already hold at a common stage. In
particular the dimension of the invariants is additive in short exact sequences of
finite-dimensional representations over a field in which `#G` is invertible.

A functor `F : ModuleCat A ⥤ ModuleCat B` carries a representation `σ` of `G` by `A`-linear maps
on `M` to the representation `g ↦ F(σ g)` on `F(M)`, the representation-level form of Mathlib's
`CategoryTheory.Functor.mapAction`. When `G` is finite and `#G` is invertible in `A`, the averaging
projection exhibits the invariants `M^G` as a direct summand of `M`. Applying an additive `F` to
this splitting shows that the invariants of `F(M)` are exactly `F(M^G)`, embedded by the
inclusion. The main example is `F = Tor'ₙ(N, -)`, the derived functor of the tensor product in its
first variable: its invariants are `Tor'ₙ(N, M^G)`.

* `Representation.averageMap_eq_invOf_card_smul_norm`: the averaging projection is the group sum
  `Representation.norm` scaled by the inverse of the group order.
* `Representation.averageMap_apply`: the same identity evaluated at a vector.
* `Representation.averageMap_comp_ρ`: the averaging projection does not see the action.
* `Representation.IntertwiningMap.map_averageMap`: intertwining maps commute with averaging.
* `Convex.averageMap_mem`: an invariant convex set contains the average of the orbit of each of
  its points, which is a fixed point.
* `Representation.range_norm_eq_invariants`: the group sum `Representation.norm ρ` has the
  invariants as its range.
* `Representation.range_norm_eq_invariants_of_projective`: the same conclusion without
  inverting the group order, when the underlying group-algebra module is projective.
* `Representation.range_norm_trivial`: for trivial coefficients, the range of the norm is the ideal
  generated by the group order.
* `Representation.norm_trivial_apply`: for trivial coefficients, the norm is multiplication by
  the group order.
* `Representation.norm_mul_norm`: the group sum squares to the group order times itself,
  `norm ρ * norm ρ = |G| • norm ρ`.
* `Representation.exists_invariant_preimage_of_surjective_of_projective`: a surjective
  equivariant additive map, possibly between representations over different coefficient rings,
  lifts invariant vectors when its target is projective over the target group algebra.
* `Representation.IntertwiningMap.invariantsMap`: an intertwining map induces a linear map on
  invariants, injective when the intertwining map is, functorially
  (`Representation.IntertwiningMap.invariantsMap_id`, `invariantsMap_comp`); for an equivalence it
  is `Representation.Equiv.invariantsLinearEquiv`
  (`Representation.Equiv.toLinearMap_invariantsLinearEquiv`).
* `Representation.Equiv.invariantsLinearEquiv`: equivalent representations have isomorphic
  invariants, and `Representation.Equiv.apply_mem_invariants_iff`: an equivalence detects
  invariance of a vector.
* `Representation.Equiv.quotientToInvariants`: for a normal subgroup `S`, an equivalence of
  representations of `G` is an equivalence of the representations of `G ⧸ S` on the
  `S`-invariants.
* `Representation.invariants_comp_of_surjective`: restriction along a surjective homomorphism
  does not change the invariants.
* `Representation.invariants_comp_comp_subtype`: the invariants of `ρ.comp φ` under a subgroup
  `U` are the invariants of `ρ` under its image `φ(U)`.
* `Representation.map_subtype_invariants_quotientToInvariants`: invariants in stages, for a normal
  subgroup `S` the `G ⧸ S`-invariants of `V^S` are `V^G` as submodules of `V`; as a linear
  equivalence, `Representation.quotientToInvariantsInvariantsEquiv`.
* `Representation.invariants_comp_subtype_subgroupOf`: for `U' ≤ U`, the invariants of `ρ|_U`
  under `U'.subgroupOf U` are the `U'`-invariants of `ρ`.
* `Representation.invariants_prod`, `Representation.invariants_directSum`: the invariants of a
  direct sum are the product of the invariants.
* `Representation.prod_comp`, `Representation.directSum_comp`: restricting a direct sum along a
  homomorphism gives the direct sum of the restrictions.
* `Representation.map_subtype_invariants_subrepresentation`: the invariants of the restriction to
  a `G`-stable submodule `W` are `ρ.invariants ⊓ W`.
* `Representation.invariantsSubrepresentation`: the invariants `V^G` as a subrepresentation, on
  which `G` acts trivially (`instIsTrivialToRepresentationInvariantsSubrepresentation`); it is
  `⊤` exactly when the action is trivial (`invariantsSubrepresentation_eq_top_iff`).
* `Representation.exists_isIrreducible_mem_of_mem_invariants`: over a field, every nonzero
  invariant vector lies in an irreducible subrepresentation.
* `Representation.tmul_mem_invariants_tprod`: the tensor product of invariant vectors is
  invariant.
* `Representation.finrank_invariants_tprod_of_comp`: invariant dimensions of tensor products may
  be compared along a surjective homomorphism of groups.
* `Rep.invariantsFunctor_map_surjective_of_projective`: taking invariants preserves
  a surjective morphism of representations whose target is projective over the group algebra.
* `Rep.ρ_apply_of_mem_ker`: a vector killed by `ρ(g) - 1` is fixed by `g`.
* `Rep.applyAsHom_trivial_sub_id_apply`, `Rep.norm_trivial_hom_apply`: for the trivial
  representation, `ρ(g) - 𝟙` vanishes and the norm is multiplication by the group order.
* `Rep.trivialHomEquivInvariants`: the intertwiners out of the trivial line are the invariant
  vectors.
* `Rep.FiniteCyclicGroup.invariants_eq_ker_apply_sub`: for a cyclic group, the invariants are the
  kernel of the action of a generator minus the identity.
* `Representation.mem_invariants_iff_of_closure_eq_top`: invariance may be tested on a generating
  set.
* `Representation.IsIrreducible.invariants_eq_bot`: a nontrivial irreducible representation has no
  nonzero invariant vector.
* `Representation.IsIrreducible.invariants_eq_bot_of_finrank_ne_one`: the dimension-based
  specialization.
* `Representation.IsIrreducible.eq_trivial_of_invariants_ne_bot` and
  `Representation.IsIrreducible.finrank_eq_one_of_invariants_ne_bot`: the two contrapositives, which
  turn a nonzero invariant vector of an irreducible representation into triviality and into
  dimension one.
* `Rep.quotientToInvariantsFunctor` is additive.
* `Rep.invariantsFunctor_map_hom_apply_coe`: the image of an invariant under
  `(invariantsFunctor k G).map f` is its image under `f`.
* `Rep.invariantsFunctor_map_surjective`: when `#G` is invertible in `k`, taking invariants
  preserves surjective morphisms of representations; hence instances saying that it preserves
  epimorphisms, homology and finite colimits.
* `Rep.preservesEpimorphisms_invariantsFunctor_iff`: for a finite group, taking invariants
  preserves epimorphisms if and only if `#G` is a unit in `k`.
* `Rep.exists_map_apply_eq_of_isColimit`: if the image in a filtered colimit of a vector is
  fixed by finitely many group elements, so is its image at some later stage.
* An instance saying that invariants of a finitely generated group, in particular of a finite
  group, preserve filtered colimits.
* `CategoryTheory.Functor.mapRepresentation`: the representation `g ↦ F(σ g)` on `F(M)`.
* `CategoryTheory.Functor.invariants_mapRepresentation` and
  `CategoryTheory.Functor.map_ofHom_subtype_invariants_injective`: when `#G` is invertible, an
  additive functor identifies `F(M^G)` with the invariants of `F(M)`.
* `TauCeti.FDRep.finrank_invariants_add_of_shortExact`: when `#G` is invertible, the dimension
  of the invariants is additive in short exact sequences of finite-dimensional representations.
-/
public section

namespace Representation

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
variable (ρ : Representation k G V) [Fintype G] [Invertible (Fintype.card G : k)]

end Representation

namespace Convex

end Convex

namespace Representation

-- Stated over `Representation.trivial k H k`, the form to which `simp` reduces
-- `(Rep.trivial k H k).ρ`, so that it fires.
/-- For trivial coefficients, the range of the norm is the ideal generated by the group order. -/
@[simp]
theorem range_norm_trivial (k H : Type*) [CommSemiring k] [Group H] [Fintype H] :
    LinearMap.range (Representation.trivial k H k).norm = Ideal.span {(Nat.card H : k)} := by
  ext x
  simp [Representation.norm, Ideal.mem_span_singleton', mul_comm]

end Representation

namespace Representation

section Subrepresentation

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V) {W : Submodule k V} (hW : ∀ g, W ≤ W.comap (ρ g))

-- Not `@[simp]`: Mathlib's `@[simp] Representation.mem_invariants` already rewrites the left-hand
-- side, so the attribute would be a `simpNF` violation. This is the `rw`-usable form.

end Subrepresentation

section Quotient

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V)

end Quotient

end Representation

namespace Representation

open scoped MonoidAlgebra

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]

section Finite

variable [Fintype G]

end Finite

section ChangeRings

variable {l : Type*} [CommRing l] [Finite G]
variable {X : Type*} [AddCommGroup X] [Module l X]

end ChangeRings

end Representation

namespace Representation.IntertwiningMap

variable {k G V W : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] {ρ : Representation k G V} {σ : Representation k G W}

end Representation.IntertwiningMap

namespace Representation.Equiv

variable {k G V W : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] {ρ : Representation k G V} {σ : Representation k G W}

end Representation.Equiv

namespace Representation

variable {k G H V V' W W' : Type*} [CommRing k] [Group G] [Group H]
  [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']
  [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k W']

end Representation

namespace Rep

open CategoryTheory
open scoped MonoidAlgebra

/-- A vector in the kernel of `ρ(g) - 1` is fixed by `g`. -/
@[simp]
theorem ρ_apply_of_mem_ker {k G : Type*} [Semiring k] [CommMonoid G] (A : Rep k G) (g : G)
    (x : LinearMap.ker (applyAsHom A g - 𝟙 A).hom.toLinearMap) : A.ρ g x.val = x.val := by
  simpa [sub_hom, sub_eq_zero] using x.property

/-- For the trivial representation, `ρ(g) - 𝟙` vanishes. -/
@[simp]
theorem applyAsHom_trivial_sub_id_apply {k G : Type*} [Semiring k] [CommMonoid G] (g : G)
    (M : Type*) [AddCommGroup M] [Module k M] (x : M) :
    (applyAsHom (Rep.trivial k G M) g - 𝟙 (Rep.trivial k G M)).hom x = 0 := by
  simp [Rep.applyAsHom, sub_hom]

variable {k G : Type*} [CommRing k] [Group G]

end Rep

namespace Representation.IsIrreducible

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]

end Representation.IsIrreducible

namespace Rep.FiniteCyclicGroup

variable {R G : Type*} [CommRing R] [Group G] (M : Rep R G) (g : G)

/-- If `g` generates `G`, the invariants of a representation are the kernel of `ρ(g) - 1`. -/
theorem invariants_eq_ker_apply_sub (hg : ∀ x, x ∈ Subgroup.zpowers g) :
    M.ρ.invariants = LinearMap.ker (M.ρ g - LinearMap.id) := by
  ext x
  simpa [sub_eq_zero] using
    Representation.mem_invariants_iff_of_forall_mem_zpowers M.ρ g hg x

end Rep.FiniteCyclicGroup

namespace TauCeti

variable {k G : Type*} [CommRing k] [Group G] (S : Subgroup G) [S.Normal]

/-- Taking `S`-invariants is additive, so it maps short complexes of representations of `G` to
short complexes of representations of `G ⧸ S`. -/
instance : (Rep.quotientToInvariantsFunctor k S).Additive where

end TauCeti

namespace Rep

open CategoryTheory CategoryTheory.Limits

universe u v w

section Invertible

variable {k : Type u} {G : Type v} [CommRing k] [Group G] [Fintype G]
  [Invertible (Fintype.card G : k)]

end Invertible

section Filtered

variable {k : Type u} {G : Type v} [CommRing k] [Group G]

end Filtered

end Rep

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe u v

variable {k : Type u} {G : Type v} [Field k] [Group G] [NeZero (Nat.card G : k)]

end TauCeti

namespace CategoryTheory.Functor

universe u v u' v'

section Monoid

variable {A : Type u} {B : Type u'} [Ring A] [Ring B] {G : Type*} [Monoid G]
  {M : Type v} [AddCommGroup M] [Module A M] (F : ModuleCat.{v} A ⥤ ModuleCat.{v'} B)

end Monoid

section Injective

variable {A : Type u} {B : Type u'} [CommRing A] [Ring B] {G : Type*} [Group G]
  {M : Type v} [AddCommGroup M] [Module A M] (F : ModuleCat.{v} A ⥤ ModuleCat.{v'} B)

variable [Fintype G] [Invertible (Fintype.card G : A)] (σ : Representation A G M)

end Injective

variable {A : Type u} {B : Type u'} [CommRing A] [CommRing B] {G : Type*} [Group G]
  {M : Type v} [AddCommGroup M] [Module A M] (F : ModuleCat.{v} A ⥤ ModuleCat.{v'} B)

variable [Fintype G] [Invertible (Fintype.card G : A)] (σ : Representation A G M) [F.Additive]

end CategoryTheory.Functor
