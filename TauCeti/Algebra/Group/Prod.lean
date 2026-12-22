/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Commute.Hom
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Submonoid.Operations
public import Backport.Patch.Mathlib.Algebra.Group.Prod
public import Backport.Patch.Mathlib.Logic.Equiv.Set
public import Backport.Patch.Mathlib.Order.Hom.Basic


/-!
A product of two monoids is their coproduct in commutative monoids: a homomorphism
`M × N →* P` with `P` commutative is the same data as a pair of homomorphisms `M →* P` and
`N →* P`, recovered by restricting along the two inclusions. Mathlib has the two directions
separately, as `MonoidHom.coprod` and composition with `MonoidHom.inl` and `MonoidHom.inr`,
together with the fact that they are mutually inverse; this file packages them as the
corresponding equivalence.

For a homomorphism `f : M × N →* P` into a group, the triangular map
`(m, n) ↦ (m, f (m, n))` is surjective exactly when its second component on `{1} × N` is
surjective. The additive version gives the same criterion for additive homomorphisms, without
any scalar or topological assumptions. For a homomorphism `f : M →* P` into a commutative group,
the kernel of `(m, p) ↦ f m * p` is the graph of `m ↦ (f m)⁻¹`, so it is isomorphic to `M`, and
more generally its fibre over `p` is the graph of `m ↦ p / f m`. A homomorphism out of `M` that
kills the second factor of a splitting `M ≃* N × P` only sees the first factor.

The file also records the value and the inverse of a product `MulEquiv.prodCongr` of two
multiplicative isomorphisms, which Mathlib states only for the underlying `Equiv.prodCongr`, the
fact that a product of automorphisms of order dividing `m` has order dividing `m`, and
recognizes a commutative monoid with projections and inclusions satisfying the biproduct
identities as the product of the two factors.

* `MonoidHom.coprodEquiv`: the multiplicative equivalence `((M →* P) × (N →* P)) ≃* (M × N →* P)`
  for `P` a commutative monoid.
* `MonoidHom.mkerCoprodIdEquiv`: for `f : M →* P` into a commutative group, the isomorphism
  `m ↦ (m, (f m)⁻¹)` from `M` onto the kernel of `(m, p) ↦ f m * p`.
* `MulEquiv.ofProdCoprod`: the multiplicative equivalence `P ≃* A × B` determined by
  projections `P →* A`, `P →* B` and inclusions `A →* P`, `B →* P` satisfying the biproduct
  identities.

* `MonoidHom.surjective_fst_prod_iff`: the triangular map `(m, n) ↦ (m, f (m, n))` is surjective
  if and only if `f.comp (MonoidHom.inr M N)` is.
* `MonoidHom.preimage_coprod_id_singleton`: the fibre of `(m, p) ↦ f m * p` over `p` is the graph
  of `m ↦ p / f m`.
* `MonoidHom.commute_apply_mk_one_apply_one_mk`: a homomorphism out of `M × N` sends the two
  factors to commuting elements.
* `MonoidHom.apply_mk_one_apply_one_mk`: for an action `f : M × N →* MulAut G`, acting by `(1, n)`
  and then by `(m, 1)` is acting by `(m, n)`.
* `MonoidHom.apply_eq_apply_symm_fst_of_forall`: a homomorphism killing the second factor of a
  splitting `e : M ≃* N × P` only depends on the first component of `e x`.
* `MulEquiv.prodCongr_apply`, `MulEquiv.prodCongr_symm`: the product of two isomorphisms acts
  componentwise, and its inverse is the product of the inverses.
* `MulEquiv.iterate_prodCongr_eq_id`: the product of two automorphisms of order dividing `m` has
  order dividing `m`.
* `powMonoidHom_prod`, `nsmulAddMonoidHom_prod`: the `n`-th power / multiplication-by-`n` map on
  a product of commutative monoids is the product of those maps on the factors.
* `Subgroup.range_powMonoidHom_prod`, `AddSubgroup.range_nsmulAddMonoidHom_prod`: the subgroup of
  `n`-th powers / `n`-multiples in a product is the product of those subgroups on the factors.
-/

public section

namespace MonoidHom

section CoprodEquiv

variable {M N P : Type*} [MulOneClass M] [MulOneClass N] [CommMonoid P]

end CoprodEquiv

variable {M N P : Type*} [MulOneClass M] [MulOneClass N] [Group P]

section ProductAction

variable {M N : Type*} [MulOneClass M] [MulOneClass N]

end ProductAction

section MkerCoprodId

variable {M P : Type*} [MulOneClass M] [CommGroup P]

end MkerCoprodId

end MonoidHom

namespace MulEquiv

variable {M N M' N' : Type*} [MulOneClass M] [MulOneClass N] [MulOneClass M'] [MulOneClass N']

section ofProdCoprod

variable {P A B : Type*} [CommMonoid P] [MulOneClass A] [MulOneClass B]
  (fst : P →* A) (snd : P →* B) (inl : A →* P) (inr : B →* P)
  (h : (inl.coprod inr).comp (fst.prod snd) = MonoidHom.id P)
  (fst_inl : fst.comp inl = MonoidHom.id A) (fst_inr : fst.comp inr = 1)
  (snd_inl : snd.comp inl = 1) (snd_inr : snd.comp inr = MonoidHom.id B)

end ofProdCoprod

end MulEquiv

/-- The `n`-th power map on a product of commutative monoids is the product of the `n`-th power
maps on the factors. -/
@[to_additive nsmulAddMonoidHom_prod
/-- Multiplication by `n` on a product of commutative additive monoids is the product of
multiplication by `n` on the factors. -/]
theorem powMonoidHom_prod {A B : Type*} [CommMonoid A] [CommMonoid B] (n : ℕ) :
    (powMonoidHom n : A × B →* A × B) = (powMonoidHom n).prodMap (powMonoidHom n) := by
  ext x <;> simp

namespace Subgroup

/-- The subgroup of `n`-th powers in a product is the product of the subgroups of `n`-th
powers. -/
@[to_additive range_nsmulAddMonoidHom_prod
  /-- The subgroup of `n`-multiples in a product is the product of the subgroups of
  `n`-multiples. -/]
theorem range_powMonoidHom_prod {A B : Type*} [CommGroup A] [CommGroup B] (n : ℕ) :
    (powMonoidHom n : A × B →* A × B).range =
      (powMonoidHom n : A →* A).range.prod (powMonoidHom n : B →* B).range := by
  rw [powMonoidHom_prod, MonoidHom.range_prodMap]

end Subgroup
