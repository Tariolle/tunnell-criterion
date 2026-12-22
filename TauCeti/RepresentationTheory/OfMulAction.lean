/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RepresentationTheory.Rep.Basic
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import Backport.Patch.Mathlib.RepresentationTheory.Invariants


/-!
If monoids `G` and `H` act on a type `X` and the two actions commute, then the permutation
representations `Representation.ofMulAction k G X` and `Representation.ofMulAction k H X` on the
free `k`-module `k[X]` commute with each other. For the left and right multiplication actions of
a group `G`, that is, commuting actions of `G` and `Gᵐᵒᵖ`, this makes `k[X]` a `k[G]`-bimodule.
On `k[G]` itself, the left regular representation `Representation.ofMulAction k G G` is left
multiplication by the monomials `single g 1`. Its equivariant endomorphism corresponding to
`x : k[G]` under `Rep.leftRegularHomEquiv` is right multiplication by `x`, and the morphism
`Rep.leftRegularHom A x` from `k[G]` to a representation `A` is `a ↦ a • x`.

When `G` and `H` are groups, `G` permutes the `H`-orbits, and the orbit sums of `k[X]` along the
`H`-orbits are equivariant: the sum of the coefficients of `g • v` along the `H`-orbit of `g • x`
is the sum of the coefficients of `v` along the `H`-orbit of `x`. Hence if `g` fixes
`∑ i ∈ s, h i • v` for a family `h : ι → H` and `#s` is cancellable in `k`, then the `H`-orbit
sums of `v` are invariant under `g`. The orbit sums of `v` are the finitely supported function
`v.coeff.mapDomain (Quotient.mk (MulAction.orbitRel H X))` on the orbit space.

For a finite group `G`, the coefficient of the norm `∑ g, g • v` at `x` is `∑ g, v(g • x)`. In
particular the norm of the basis vector at `x` has coefficient `|G_x|` at `x` and vanishes off the
orbit of `x`, while a vector fixed by `G` has constant coefficients along each orbit, so it is
determined by its coefficients at a set of orbit representatives. These are the inputs of the
computation of the low-degree Tate cohomology of `k[X]`.

Over a commutative ring `k`, the invariants of `k[X]` under a group `I` acting on a set `X` are
free on the finite orbits, with the orbit sums as basis: an invariant vector has coefficients
constant along orbits, so it vanishes on the infinite ones. When `X` is finite this basis is
indexed by the orbit space `MulAction.orbitRel.Quotient I X`. If `I`
is a normal subgroup of a group `D` acting on `X`, then `D ⧸ I` permutes the `I`-orbits, and the
orbit sums identify the permutation representation of `D ⧸ I` on the free module on the `I`-orbits
with the representation of `D ⧸ I` on the `I`-invariants of `k[X]` (Mathlib's
`Representation.quotientToInvariants`). In arithmetic applications `D` and `I` are a
decomposition group and its inertia subgroup, acting on the cosets of a subgroup of a finite
Galois group.

* `TauCeti.commute_ofMulAction`: commuting actions on `X` give commuting permutation
  representations on `k[X]`.
* `Representation.ofMulAction_comp_subtype`: restricting a permutation representation to a
  subgroup gives the permutation representation of the subgroup.
* `Representation.IntertwiningMap.coeff_ofMulAction_single_smul`: the matrix entries of an
  intertwining map between permutation representations are invariant under the diagonal action.
* `TauCeti.single_mul_eq_smul_ofMulAction`: on `k[G]`, left multiplication by a monomial
  `single g c` is `c` times the left regular action of `g`.
* `Representation.leftRegular_apply_eq_single_mul`: the left regular action of `g` is left
  multiplication by `single g 1`.
* `Representation.IntertwiningMap.apply_eq_mul_apply_single_one`: an endomorphism of the left
  regular representation, as an intertwining map, is right multiplication by its value at `1`.
* `Rep.leftRegularHomEquiv_symm_apply`: equivariant endomorphisms of the left regular
  representation are right multiplications.
* `Rep.leftRegularHom_hom_apply`: the morphism `Rep.leftRegularHom A x` out of the left regular
  representation sends `a : k[G]` to `a • x`.
* `TauCeti.mapDomain_orbitRel_mk_coeff_ofMulAction`: the orbit sums of `k[X]` are invariant
  under the permutation representation.
* `TauCeti.mapDomain_orbitRel_mk_coeff_ofMulAction_smul`: for commuting actions of `G` and `H`,
  the `H`-orbit sums of `g • v` at `g • x` are those of `v` at `x`.
* `TauCeti.mapDomain_orbitRel_mk_coeff_smul_of_ofMulAction_sum`: if `g` fixes
  `∑ i ∈ s, h i • v` and `#s` is cancellable, the `H`-orbit sums of `v` are `g`-invariant.
* `TauCeti.coeff_smul_of_forall_ofMulAction_eq`: a fixed vector of `k[X]` has the same coefficient
  at every point of an orbit.
* `TauCeti.eq_of_coeff_out_eq_of_forall_ofMulAction_eq`: two fixed vectors of `k[X]` agreeing at
  the chosen representative of every orbit are equal.
* `TauCeti.coeff_norm_ofMulAction`: the coefficients of the norm of a vector of `k[X]`.
* `TauCeti.coeff_norm_ofMulAction_single_self`,
  `TauCeti.coeff_norm_ofMulAction_single_of_notMem_orbit`: the norm of the basis vector at `x` has
  coefficient `|G_x|` at `x` and vanishes off the orbit of `x`.
* `TauCeti.mem_invariants_ofMulAction_iff`: a vector of `k[X]` is invariant exactly when its
  coefficients are constant along orbits.
* `TauCeti.coeff_eq_zero_of_mem_invariants_of_infinite`: an invariant vector of `k[X]` vanishes
  on the infinite orbits.
* `TauCeti.invariantFiniteOrbitSumBasis`: the orbit-sum basis of the invariants of `k[X]`, indexed
  by the finite orbits.
* `TauCeti.coeff_invariantFiniteOrbitSumBasis`, `TauCeti.invariantFiniteOrbitSumBasis_mk_eq_sum`:
  the basis vector at a finite orbit is the indicator of the orbit, the sum of the basis vectors at
  its points.
* `TauCeti.invariantOrbitSumBasis`: for finite `X`, the orbit-sum basis indexed by the orbit
  space.
* `TauCeti.coeff_invariantOrbitSumBasis`, `TauCeti.invariantOrbitSumBasis_mk_eq_sum`: the basis
  vector at an orbit is the indicator of the orbit, the sum of the basis vectors at its points.
* `TauCeti.ofMulAction_invariantOrbitSumBasis_mk`: an element normalizing `I` sends the sum over
  the `I`-orbit of `x` to the sum over the `I`-orbit of its translate of `x`.
* `TauCeti.orbitSumEquiv`: for a normal subgroup `I`, the permutation representation of `D ⧸ I`
  on the `I`-orbits is equivalent to the representation of `D ⧸ I` on the `I`-invariants.

* A. Popa and D. Zagier, *An elementary proof of the Eichler–Selberg trace formula*,
  J. Reine Angew. Math. **762** (2020), 105–122, arXiv:1711.00327. The right coset sums
  `⟨ξ, K⟩` of §3 Theorem 2(a) are the orbit sums for the right action of `PSL(2, ℤ)` on the
  integral matrices of positive determinant, which commutes with the left action.
-/

public section

namespace TauCeti

open Representation

variable {k G H X : Type*} [Semiring k] [Monoid G] [Monoid H] [MulAction G X] [MulAction H X]

section LeftRegular

open scoped _root_.MonoidAlgebra

variable {k G : Type*} [CommRing k] [Monoid G]

end LeftRegular

/-! ### Orbit sums -/

open _root_.MonoidAlgebra _root_.MulAction

section Commuting

variable {G H : Type*} [Group G] [Group H] [MulAction G X] [MulAction H X] [SMulCommClass G H X]

open scoped Finset

end Commuting

/-! ### Norms and invariant vectors -/

section Norm

variable {G : Type*} [Group G] [MulAction G X]

/-- A vector of `k[X]` fixed by the permutation representation has the same coefficient at every
point of an orbit. -/
theorem coeff_smul_of_forall_ofMulAction_eq {v : k[X]} (hv : ∀ g, ofMulAction k G X g v = v)
    (g : G) (x : X) : v.coeff (g • x) = v.coeff x := by
  conv_rhs => rw [← hv g⁻¹]
  rw [coeff_ofMulAction, inv_inv]

/-- Two vectors of `k[X]` fixed by the permutation representation are equal as soon as they agree
at the chosen representative of every orbit. -/
theorem eq_of_coeff_out_eq_of_forall_ofMulAction_eq {v w : k[X]}
    (hv : ∀ g, ofMulAction k G X g v = v) (hw : ∀ g, ofMulAction k G X g w = w)
    (h : ∀ ω : MulAction.orbitRel.Quotient G X, v.coeff ω.out = w.coeff ω.out) : v = w := by
  ext x
  obtain ⟨g, hg⟩ : ∃ g : G, g • x = (Quotient.mk (MulAction.orbitRel G X) x).out :=
    Quotient.mk_out (s := MulAction.orbitRel G X) x
  rw [← coeff_smul_of_forall_ofMulAction_eq hv g, ← coeff_smul_of_forall_ofMulAction_eq hw g, hg,
    h]

variable [Fintype G]

/-- The coefficient of the norm `∑ g, g • v` of `v : k[X]` at `x` is the sum of the coefficients of
`v` at the points `g • x`. -/
@[simp]
theorem coeff_norm_ofMulAction (v : k[X]) (x : X) :
    ((ofMulAction k G X).norm v).coeff x = ∑ g : G, v.coeff (g • x) := by
  simp only [Representation.norm, LinearMap.sum_apply, coeff_sum, Finsupp.finsetSum_apply,
    coeff_ofMulAction]
  exact Fintype.sum_equiv (Equiv.inv G) _ _ fun _ ↦ rfl

/-- The norm of `single x r` has coefficient `|G_x| • r` at `x`, where `G_x` is the stabilizer
of `x`. -/
theorem coeff_norm_ofMulAction_single_self (x : X) (r : k) :
    ((ofMulAction k G X).norm (single x r)).coeff x = Nat.card (stabilizer G x) • r := by
  classical
  simp [coeff_single, Finsupp.single_apply, Finset.sum_ite, Nat.card_eq_fintype_card,
    Fintype.card_subtype, eq_comm]

/-- The norm of `single x r` vanishes off the orbit of `x`. -/
theorem coeff_norm_ofMulAction_single_of_notMem_orbit {x y : X} (h : y ∉ orbit G x) (r : k) :
    ((ofMulAction k G X).norm (single x r)).coeff y = 0 := by
  classical
  simp_all [coeff_single, mem_orbit_iff, ← inv_smul_eq_iff]

end Norm

/-! ### The orbit-sum basis of the invariants -/

section OrbitSumBasis

variable {k I X : Type*} [CommRing k] [Group I] [MulAction I X]

/-- A vector of `k[X]` is invariant under the permutation representation exactly when its
coefficients are constant along the orbits. -/
theorem mem_invariants_ofMulAction_iff {v : k[X]} :
    v ∈ (ofMulAction k I X).invariants ↔ ∀ (g : I) (x : X), v.coeff (g • x) = v.coeff x := by
  refine ⟨fun hv ↦ coeff_smul_of_forall_ofMulAction_eq hv, fun hv g ↦ ?_⟩
  ext x
  rw [coeff_ofMulAction, hv]

/-- An invariant vector of `k[X]` vanishes on every infinite orbit: its coefficients are constant
along orbits and finitely supported. -/
theorem coeff_eq_zero_of_mem_invariants_of_infinite {v : k[X]}
    (hv : v ∈ (ofMulAction k I X).invariants) {x : X} (hx : (orbit I x).Infinite) :
    v.coeff x = 0 := by
  by_contra h
  refine hx (v.coeff.support.finite_toSet.subset ?_)
  rintro _ ⟨g, rfl⟩
  exact Finsupp.mem_support_iff.2 ((coeff_smul_of_forall_ofMulAction_eq hv g x).symm ▸ h)

variable (k I X)

open Classical in
/-- The coefficients of an invariant vector of `k[X]`, as a finitely supported function on the
finite orbits; the inverse sends such a function to the vector with that coefficient at each point
of the corresponding orbit, and zero on the infinite orbits. -/
private noncomputable def invariantsFiniteOrbitEquiv :
    (ofMulAction k I X).invariants ≃ₗ[k] ({ω : orbitRel.Quotient I X // ω.orbit.Finite} →₀ k) where
  toFun v := Finsupp.subtypeDomain _ <| Finsupp.ofSupportFinite
    (fun ω ↦ Quotient.liftOn' ω (v : k[X]).coeff fun _ _ ⟨g, hg⟩ ↦ by
      rw [← hg]
      exact coeff_smul_of_forall_ofMulAction_eq v.property g _)
    (((v : k[X]).coeff.support.finite_toSet.image (Quotient.mk (orbitRel I X))).subset
      fun ω hω ↦ by
        induction ω using Quotient.inductionOn' with
        | h x => exact ⟨x, Finsupp.mem_support_iff.2 hω, rfl⟩)
  map_add' v w := Finsupp.ext fun ⟨ω, _⟩ ↦ by
    induction ω using Quotient.inductionOn' with
    | h x => simp [Finsupp.ofSupportFinite_coe, Quotient.liftOn'_mk'']
  map_smul' r v := Finsupp.ext fun ⟨ω, _⟩ ↦ by
    induction ω using Quotient.inductionOn' with
    | h x => simp [Finsupp.ofSupportFinite_coe, Quotient.liftOn'_mk'']
  invFun c := ⟨ofCoeff (Finsupp.ofSupportFinite (fun x ↦ c.extendDomain ⟦x⟧)
      ((c.support.finite_toSet.biUnion fun ω _ ↦ ω.property).subset fun x hx ↦ by
        rw [Function.mem_support, Finsupp.extendDomain_apply] at hx
        split_ifs at hx
        · exact Set.mem_biUnion (Finsupp.mem_support_iff.2 hx) (mem_orbit_self x)
        · exact absurd rfl hx)),
    (mem_invariants_ofMulAction_iff).2 fun g x ↦ by
      simp only [Finsupp.ofSupportFinite_coe]
      exact congrArg _ (Quotient.sound (mem_orbit x g))⟩
  left_inv v := Subtype.ext <| by
    ext x
    simp only [Finsupp.ofSupportFinite_coe, Finsupp.extendDomain_apply]
    split_ifs with h
    · simp [Finsupp.ofSupportFinite_coe, Quotient.liftOn'_mk'']
    · exact (coeff_eq_zero_of_mem_invariants_of_infinite v.property h).symm
  right_inv c := Finsupp.ext fun ⟨ω, hω⟩ ↦ by
    induction ω using Quotient.inductionOn' with
    | h x =>
      have hx : (orbit I x).Finite := hω
      simp [Finsupp.ofSupportFinite_coe, Quotient.liftOn'_mk'', hx]

/-- **The orbit-sum basis.** For a group `I` acting on a set `X`, the invariants of the permutation
representation `k[X]` are free on the finite orbits: the basis vector at a finite orbit `ω` is the
orbit sum `∑ x ∈ ω, x` (`TauCeti.invariantFiniteOrbitSumBasis_mk_eq_sum`). -/
noncomputable def invariantFiniteOrbitSumBasis :
    Module.Basis {ω : orbitRel.Quotient I X // ω.orbit.Finite} k (ofMulAction k I X).invariants :=
  .ofRepr (invariantsFiniteOrbitEquiv k I X)

variable {k I X}

/-- The coordinate of an invariant vector at the finite orbit of `x` is its coefficient at `x`. -/
@[simp]
theorem invariantFiniteOrbitSumBasis_repr_mk (v : (ofMulAction k I X).invariants) {x : X}
    (hx : (orbit I x).Finite) :
    (invariantFiniteOrbitSumBasis k I X).repr v ⟨⟦x⟧, hx⟩ = (v : k[X]).coeff x := by
  simp [invariantFiniteOrbitSumBasis, invariantsFiniteOrbitEquiv, Finsupp.ofSupportFinite_coe,
    Quotient.liftOn'_mk'']

variable (k I X) [Finite X]

/-- **The orbit-sum basis.** For a group `I` acting on a finite set `X`, the invariants of the
permutation representation `k[X]` are free on the orbit space: the basis vector at an orbit `ω`
is the orbit sum `∑ x ∈ ω, x` (`TauCeti.invariantOrbitSumBasis_mk_eq_sum`). This is
`TauCeti.invariantFiniteOrbitSumBasis`, every orbit being finite. -/
noncomputable def invariantOrbitSumBasis :
    Module.Basis (orbitRel.Quotient I X) k (ofMulAction k I X).invariants :=
  (invariantFiniteOrbitSumBasis k I X).reindex (Equiv.subtypeUnivEquiv fun _ ↦ Set.toFinite _)

variable {k I X}

/-- The coordinate of an invariant vector at the orbit of `x` is its coefficient at `x`. -/
@[simp]
theorem invariantOrbitSumBasis_repr_mk (v : (ofMulAction k I X).invariants) (x : X) :
    (invariantOrbitSumBasis k I X).repr v ⟦x⟧ = (v : k[X]).coeff x :=
  invariantFiniteOrbitSumBasis_repr_mk v (Set.toFinite _)

/-- The vector with coordinates `c` in the orbit-sum basis has coefficient `c ⟦x⟧` at `x`. -/
@[simp]
theorem coeff_invariantOrbitSumBasis_equivFun_symm (c : orbitRel.Quotient I X → k) (x : X) :
    (((invariantOrbitSumBasis k I X).equivFun.symm c : _) : k[X]).coeff x = c ⟦x⟧ := by
  rw [← invariantOrbitSumBasis_repr_mk, ← Module.Basis.equivFun_apply,
    LinearEquiv.apply_symm_apply]

end OrbitSumBasis

/-! ### Equivariance of orbit sums under a normal subgroup -/

section Equivariance

variable (k : Type*) {D X : Type*} [CommRing k] [Group D] [MulAction D X] [Finite X]
  (I : Subgroup D)

variable (X)

variable [I.Normal]

variable {k X I}

end Equivariance

end TauCeti
