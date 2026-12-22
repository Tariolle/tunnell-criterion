/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Operations
public import Backport.Patch.Mathlib.Algebra.Algebra.Hom
public import Backport.Patch.Mathlib.Algebra.Order.Group.Action


/-!
`Submodule.map` preserves arbitrary suprema (`Submodule.map_iSup`), and along an injective map it
also preserves infima (`Submodule.map_inf`) and hence disjointness (`Submodule.disjoint_map`).  This
file records what those facts say about a family of submodules indexed by a `Finset`: pushing it
forward along a (semi)linear map turns a spanning family into one spanning the range of the map,
and along an injective map it leaves an independent family independent.

The finite-set form is what a decomposition of a module into a `Finset` of submodules needs, as in
`TauCeti/RingTheory/KrullSchmidt/Existence.lean`, when it is transported along a linear map. An
injective semilinear endomorphism mapping a finite submodule `N` into itself is surjective on `N`,
so `N.map f = N`; this applies both to regular scalar actions on finite submodules and to
regular-determinant matrix maps on finite product submodules `I^ι`.

The file also describes two maps between submodule lattices: the inverse of the interval
isomorphism `Submodule.mapIic` is the inverse image along the inclusion, and an injective map
restricted to `B` carries the trace `A.comap B.subtype` of `A` in `B` onto the trace of `A.map f`
in `B.map f`. The subquotient identifications in `TauCeti/Algebra/Module/Submodule/Quotient.lean`
use both. For a surjective semilinear map, inverse image identifies the target's submodules
with the source's submodules containing the kernel, including when the scalar homomorphism
is a surjection rather than an isomorphism. For a scalar tower `k`-`A`-`M` and any `k`-submodule `I`
of `A`, every `A`-linear map sends the scalar product `I • ⊤` into `I • ⊤`
(`Submodule.map_mem_smul_top`).

* `LinearMap.submoduleComapOrderIsoOfSurjective`: submodule correspondence along a surjection.
* `LinearMap.sup_image_map_eq_range_of_sup_eq_top`: a finite family of submodules spanning the
  whole module is carried to one spanning the range of the map.
* `LinearMap.supIndep_image_map`: an injective linear map carries an independent finite
  family of submodules to an independent one.
* `Submodule.map_eq_span_of_span_eq_top`: the image of a submodule spanned by a family of its
  vectors (for instance a basis, via `Module.Basis.span_eq`) is spanned by the images of those
  vectors.
* `Submodule.map_eq_self_of_finite`: an injective semilinear endomorphism stabilizing a finite
  submodule `N` maps `N` onto itself.
* `Submodule.mapIic_symm_apply`: the inverse of `Submodule.mapIic` takes inverse images along the
  inclusion.
* `Submodule.map_equiv_eq_iff`: a semilinear equivalence carries `p` onto `q` exactly when it
  maps a vector into `q` precisely when the vector lies in `p`.
* `LinearEquiv.map_comap_subtype_ofSubmodules`: a semilinear equivalence restricted to `p` and
  `e(p)` carries the trace of `W` in `p` onto the trace of `e(W)` in `e(p)`.
* `LinearEquiv.ofSubmodules_ofBijective_apply`: the restriction to `p` and `q` of the equivalence
  defined by a bijective map `f` agrees with `f.restrict`.
* `Submodule.map_mem_smul_top`: every `A`-linear map sends `I • ⊤` into `I • ⊤` for any
  `k`-submodule `I` of `A`.
* `Submodule.inf_restrictScalars_eq_map_comap`: `P ⊓ W` is the image of the pullback of `P` to a
  submodule `W` over a larger ring of scalars.
* `LinearMap.map_equivMapOfInjective_comap_subtype`: the restriction of an injective map to `B`
  carries the trace of `A` in `B` onto the trace of `A.map f` in `B.map f`.
-/

public section

namespace Submodule

variable {R R₂ M M₂ ι : Type*} [Semiring R] [Semiring R₂]
variable [AddCommMonoid M] [Module R M] [AddCommMonoid M₂] [Module R₂ M₂]
variable {σ₁₂ : R →+* R₂} [RingHomSurjective σ₁₂]

/-- The inverse of `Submodule.mapIic` takes the inverse image along the inclusion.  This is the
`symm`-side counterpart of Mathlib's `Submodule.coe_mapIic_apply`.

This is not a simp lemma: unfolding the inverse prevents simplification by the order
isomorphism's round-trip laws. -/
theorem mapIic_symm_apply (p : Submodule R M) (N : Set.Iic p) :
    p.mapIic.symm N = (N : Submodule R M).comap p.subtype :=
  rfl

section Equiv

variable {τ₁₂ : R →+* R₂} {τ₂₁ : R₂ →+* R} [RingHomInvPair τ₁₂ τ₂₁] [RingHomInvPair τ₂₁ τ₁₂]

end Equiv

end Submodule

namespace LinearMap

section Correspondence

variable {A B V W : Type*} [Semiring A] [Semiring B]
    [AddCommGroup V] [Module A V] [AddCommGroup W] [Module B W]
    {σ : A →+* B} [RingHomSurjective σ]

end Correspondence

variable {R R₂ M M₂ : Type*} [Semiring R] [Semiring R₂]
variable [AddCommMonoid M] [Module R M] [AddCommMonoid M₂] [Module R₂ M₂]
variable {σ₁₂ : R →+* R₂} [RingHomSurjective σ₁₂]

end LinearMap
