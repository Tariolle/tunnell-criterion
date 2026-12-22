/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RepresentationTheory.Submodule
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Stabilizer
public import Mathlib.LinearAlgebra.Basis.Defs
public import Backport.Patch.Mathlib.FieldTheory.IntermediateField.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic


/-!
Mathlib's `Subrepresentation` API records how `toSubmodule` interacts with the lattice
operations — `Subrepresentation.toSubmodule_sup` and `Subrepresentation.toSubmodule_inf`, both
`@[simp]` and both true by `rfl` — but not how it interacts with the bounded-lattice structure,
nor how it interacts with the order relations themselves, nor how it interacts with membership.
This file adds the six missing counterparts, in the same shape, together with the carriers of
`⊥` and `⊤` and membership in them. It also records that the
representation action on a subrepresentation is the restriction of the original action and
coerces to it, when an intertwining map is zero and when it is surjective in terms of the
subrepresentation its range is,
the inclusion of a subrepresentation as an intertwining map, that the group-algebra action on a
subrepresentation coerces to the original action, the canonical equivalence between the module of
the restricted representation and the corresponding submodule, that membership in a supremum of
subrepresentations is the same in the lattices of `A[G]`-submodules and of `A`-submodules, and
that a subrepresentation is minimal exactly when the `A[G]`-submodule it carries is simple.

They are stated at the typeclasses `Subrepresentation` itself asks for, so they apply wherever
the abstraction does. The `⊥` and `⊤` lemmas let proofs about extreme subrepresentations avoid
asserting the definitional unfolding of the `BoundedOrder` instance by hand; the `≤` and `<`
lemmas move an order statement between the two lattices, which is what lets a submodule-level
argument — a dimension count, say, or an orthogonal complement — settle a question about
subrepresentations; and the membership lemma does the same for a single element, so that a
carrier computed by a `toSubmodule` lemma answers a `SetLike` membership goal without unfolding
the `SetLike` instance by hand. `Subrepresentation.spanSingleton` packages the line through a
vector that every `ρ g` sends to a scalar multiple of itself, a common way to exhibit a proper
nonzero subrepresentation. `Representation.IntertwiningMap.eq_zero_iff_range_eq_bot` and
`Representation.IntertwiningMap.surjective_iff_range_eq_top` are the first consumers of the `⊥` and
`⊤` lemmas, and belong here because `⊥` and `⊤` of `Subrepresentation` have no other API: they are
`LinearMap.range_eq_bot` and `LinearMap.range_eq_top` moved up to the subrepresentation lattice,
and `Subrepresentation.subtype_eq_zero_iff` and `Subrepresentation.subtype_surjective_iff` below
are what they are proved for. In the same spirit,
`Subrepresentation.isSimpleModule_asSubmodule_iff` moves the notion of an irreducible constituent
across `Subrepresentation.subrepresentationSubmoduleOrderIso`, so that Mathlib's simple- and
semisimple-module API applies to minimal subrepresentations; being about `asSubmodule` it asks for
the coefficients to be a commutative ring, as `Subrepresentation.asSubmodule` and
`IsSimpleModule` between them do.  `Subrepresentation.isCompl_toSubmodule` and
`Subrepresentation.disjoint_toSubmodule` are two more entries in the lattice dictionary, moving
`IsCompl` and `Disjoint` across it, and stated with the rest of that dictionary at
the typeclasses `Subrepresentation` itself asks for. The same dictionary shows that the
subrepresentations of a representation on a module over a ring form a modular lattice
(`Subrepresentation.instIsModularLattice`), as the submodules do.  Finally,
`Subrepresentation.equivProdOfIsCompl` upgrades a complement to an equivalence of representations
`ρ ≃ ρ₁ × ρ₂`: `Submodule.prodEquivOfIsCompl` supplies the linear isomorphism and each `ρ g`,
being additive and preserving both summands, supplies the equivariance.  Being about
`Submodule.prodEquivOfIsCompl`, it asks for the coefficients to be a ring and the module to be a
group, as that construction does.  Its first component is the projection
`Submodule.projectionOnto` along the complement, which therefore intertwines
(`Subrepresentation.isIntertwiningMap_projectionOnto`). A vector of one summand of a disjoint pair
is fixed by `ρ g` once `ρ g v - v` lies in the other summand
(`Subrepresentation.apply_eq_self_of_disjoint`). The transpose of the projection, given by
`Representation.IsIntertwiningMap.dualMap`, extends linear forms on `ρ₁` by zero on `ρ₂`, which
includes the dual of `ρ₁` equivariantly into the dual of `ρ`. Annihilators exchange
subrepresentations of `ρ` and of its dual: `Subrepresentation.dualAnnihilator` and
`Subrepresentation.dualCoannihilator` carry `Submodule.dualAnnihilator` and
`Submodule.dualCoannihilator`.

The subrepresentations whose underlying submodule is finitely generated form a join-semilattice
(`Subrepresentation.instSemilatticeSupFG`), as the finitely generated submodules do in Mathlib, so
they can index a filtered colimit.

The subrepresentation `A[G] · v` generated by a vector is
`Representation.cyclicSubrepresentation ρ v`, the cyclic `A[G]`-submodule spanned by `v` read
through `Subrepresentation.ofSubmodule'`, so that its `A[G]`-submodule is that span
(`Representation.asSubmodule_cyclicSubrepresentation`). It is the least subrepresentation
containing `v` (`Representation.cyclicSubrepresentation_le_iff`), and its vectors are the
`A`-linear combinations of the translates `ρ g v`
(`Representation.toSubmodule_cyclicSubrepresentation`), whose span is invariant under `ρ`
(`Representation.apply_mem_span_range_apply`).

Restriction along any monoid homomorphism keeps the underlying submodule of a subrepresentation
(`Subrepresentation.res`), and the restricted subrepresentation carries the restricted
representation (`Subrepresentation.toRepresentation_res`). Restriction along a surjective monoid
homomorphism identifies the lattices of invariant submodules, keeping the underlying submodule in
both directions. In particular it preserves irreducibility, as does restriction along a monoid
isomorphism. Restriction of an algebra action along a monoid homomorphism whose image spans the
algebra keeps the invariant submodules too
(`AlgHom.mem_invtSubmodule_toMonoidHom_comp_iff_of_span_eq_top`).

* `Subrepresentation.res`
* `Subrepresentation.toRepresentation_res`
* `MonoidHom.resSubrepresentationOrderIso`
* `MonoidHom.isIrreducible_comp_surjective_iff`
* `MulEquiv.isIrreducible_comp_equiv_iff`
* `AlgHom.mem_invtSubmodule_toMonoidHom_comp_iff_of_span_eq_top`
* `Representation.apply_mem_span_range_apply`
* `Representation.cyclicSubrepresentation`
* `Representation.asSubmodule_cyclicSubrepresentation`
* `Representation.mem_cyclicSubrepresentation_self`
* `Representation.cyclicSubrepresentation_le_iff`
* `Representation.toSubmodule_cyclicSubrepresentation`
* `Representation.mem_cyclicSubrepresentation_iff`
* `Subrepresentation.mem_toSubmodule`
* `Subrepresentation.toSubmodule_bot`
* `Subrepresentation.toSubmodule_top`
* `Subrepresentation.instNontrivial`
* `Subrepresentation.spanSingleton`
* `Subrepresentation.toSubmodule_spanSingleton`
* `Subrepresentation.mem_spanSingleton`
* `Subrepresentation.self_mem_spanSingleton`
* `Subrepresentation.toSubmodule_le_toSubmodule`
* `Subrepresentation.toSubmodule_lt_toSubmodule`
* `Subrepresentation.isCompl_toSubmodule`
* `Subrepresentation.disjoint_toSubmodule`
* `Subrepresentation.instIsModularLattice`
* `Subrepresentation.toRepresentation_apply`
* `Subrepresentation.coe_toRepresentation_apply`
* `Subrepresentation.toRepresentation_pow_eq_one`
* `Subrepresentation.instIsTrivialToRepresentation`
* `Representation.IntertwiningMap.eq_zero_iff_range_eq_bot`
* `Representation.IntertwiningMap.surjective_iff_range_eq_top`
* `Subrepresentation.subtype`
* `Subrepresentation.coe_subtype`
* `Subrepresentation.toLinearMap_subtype`
* `Subrepresentation.subtype_injective`
* `Subrepresentation.range_subtype`
* `Subrepresentation.ker_subtype`
* `Subrepresentation.subtype_eq_zero_iff`
* `Subrepresentation.subtype_surjective_iff`
* `Subrepresentation.isIntertwiningMap_dualRestrict`
* `Subrepresentation.dualAnnihilator`
* `Subrepresentation.mem_dualAnnihilator`
* `Subrepresentation.dualCoannihilator`
* `Subrepresentation.mem_dualCoannihilator`
* `Subrepresentation.coe_toRepresentation_asAlgebraHom_apply`
* `Subrepresentation.asModuleEquivAsSubmodule`
* `Subrepresentation.intertwiningMapEquivLinearMapAsSubmodule`
* `Subrepresentation.mem_iSup_asSubmodule_iff`
* `Subrepresentation.isSimpleModule_asSubmodule_iff`
* `Subrepresentation.equivProdOfIsCompl`
* `Subrepresentation.isIntertwiningMap_projectionOnto`
* `Subrepresentation.apply_eq_self_of_disjoint`
* `Subrepresentation.instSemilatticeSupFG`
-/

public section

namespace Subrepresentation

variable {A G W : Type*} [Semiring A] [Monoid G] [AddCommMonoid W] [Module A W]
  {ρ : Representation A G W}

/-- The bottom subrepresentation carries the bottom subspace. -/
@[simp]
lemma toSubmodule_bot : (⊥ : Subrepresentation ρ).toSubmodule = ⊥ := rfl

/-- The top subrepresentation carries the top subspace. -/
@[simp]
lemma toSubmodule_top : (⊤ : Subrepresentation ρ).toSubmodule = ⊤ := rfl

/-- The action on a subrepresentation coerces to the original action. -/
@[simp]
theorem coe_toRepresentation_apply (S : Subrepresentation ρ) (g : G) (v : S.toSubmodule) :
    (S.toRepresentation g v : W) = ρ g v :=
  rfl

/-- **The inclusion of a subrepresentation**, as an intertwining map: the analogue of
`Submodule.subtype`, which is the linear map underlying it. -/
def subtype (ρ' : Subrepresentation ρ) :
    Representation.IntertwiningMap ρ'.toRepresentation ρ where
  toLinearMap := ρ'.toSubmodule.subtype
  isIntertwining' _ := by ext; rfl

/-- The inclusion of a subrepresentation acts by the subtype coercion. -/
@[simp]
lemma coe_subtype (ρ' : Subrepresentation ρ) : ⇑ρ'.subtype = Subtype.val := by rfl

/-- The linear map underlying the inclusion is the submodule subtype map. -/
@[simp]
lemma toLinearMap_subtype (ρ' : Subrepresentation ρ) :
    ρ'.subtype.toLinearMap = ρ'.toSubmodule.subtype := by rfl

/-- The inclusion of a subrepresentation is injective. -/
theorem subtype_injective (ρ' : Subrepresentation ρ) : Function.Injective ρ'.subtype := by
  simpa only [coe_subtype] using Subtype.val_injective

section Annihilator

variable {k H V : Type*} [CommSemiring k] [Group H] [AddCommMonoid V] [Module k V]
  {τ : Representation k H V}

end Annihilator

section AsSubmoduleEquiv

open scoped MonoidAlgebra

variable {A G W : Type*} [CommSemiring A] [Monoid G] [AddCommMonoid W] [Module A W]
  {ρ : Representation A G W}

end AsSubmoduleEquiv

section AsSubmodule

open scoped MonoidAlgebra

variable {A G W : Type*} [CommRing A] [Monoid G] [AddCommGroup W] [Module A W]
  {ρ : Representation A G W}

end AsSubmodule

section Splitting

variable {A G W : Type*} [Ring A] [Monoid G] [AddCommGroup W] [Module A W]
  {ρ : Representation A G W}

end Splitting

section FG

variable {A G W : Type*} [Semiring A] [Monoid G] [AddCommMonoid W] [Module A W]
  {ρ : Representation A G W}

end FG

section Res

variable {k : Type*} [Semiring k] {H K : Type*} [Monoid H] [Monoid K]
  {V : Type*} [AddCommMonoid V] [Module k V] {ρ : Representation k K V}

/-- The restriction of a subrepresentation of `ρ` along a monoid homomorphism `f`: the same
underlying submodule, as a subrepresentation of `ρ.comp f`. Its body is exposed so that
`Subrepresentation.toRepresentation_res` can be stated. -/
@[expose] def res (f : H →* K) (σ : Subrepresentation ρ) : Subrepresentation (ρ.comp f) where
  toSubmodule := σ.toSubmodule
  apply_mem_toSubmodule h _ hv := σ.apply_mem_toSubmodule (f h) hv

/-- Restriction along a monoid homomorphism keeps the underlying submodule. -/
@[simp]
theorem toSubmodule_res (f : H →* K) (σ : Subrepresentation ρ) :
    (σ.res f).toSubmodule = σ.toSubmodule :=
  rfl

/-- Restriction along a monoid homomorphism keeps the underlying set. -/
@[simp]
theorem coe_res (f : H →* K) (σ : Subrepresentation ρ) : (σ.res f : Set V) = σ :=
  rfl

end Res

end Subrepresentation

namespace Representation

section Cyclic

open scoped MonoidAlgebra

variable {A G W : Type*} [CommSemiring A] [Monoid G] [AddCommMonoid W] [Module A W]
  {ρ : Representation A G W}

end Cyclic

end Representation

namespace MonoidHom

variable {k : Type*} [Semiring k] {H K : Type*} [Monoid H] [Monoid K]
  {V : Type*} [AddCommMonoid V] [Module k V]

end MonoidHom

section Irreducible

variable {k : Type*} [Field k] {H K : Type*} [Monoid H] [Monoid K]
  {V : Type*} [AddCommGroup V] [Module k V]

end Irreducible
