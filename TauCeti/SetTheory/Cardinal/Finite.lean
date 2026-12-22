/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Denumerable
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.NatCard
public import Backport.Patch.Mathlib.SetTheory.Cardinal.Finite
public import Backport.Patch.Mathlib.SetTheory.Ordinal.Arithmetic


/-!
Mathlib's `Nat.card_pi` computes the cardinality of a product `∀ i, X i` over a finite index type.
This file allows an arbitrary index type, provided that all factors outside a finite set `s` have
exactly one element: the product then has the cardinality of its factors over `s`. Such products
arise as restricted-product-like objects, for instance a cohomology group of a product of modules
in which only finitely many factors contribute.

The file also compares the ranges of two maps `f` and `f'` with `e' ∘ f = f' ∘ e`, where `e` is
surjective and `e'` is injective on the range of `f`: `e'` maps the range of `f` bijectively onto
the range of `f'`.
For instance, two linear maps intertwined by linear equivalences on the source and on the target
have ranges of the same cardinality; this is a counting step of exact-sequence arguments.

For countable types, equality of extended natural cardinalities also gives an equivalence,
including when both types are infinite. A finite nonempty power `κ → ι` of an infinite type `ι`
has the cardinality of `ι`, so it is equivalent to `ι`; for instance, for a cover indexed by an
infinite type, the index tuples of a Čech term are in bijection with the indices.

Finally, the cardinality `Nat.card` of an infinite type is `0`, and `0` is coprime only to `1`, so a
type whose cardinality is coprime to that of an infinite type has `Nat.card` equal to `1`, and in
particular is a subsingleton. For the same reason a type whose `Nat.card` is a power `q ^ k` of a
nonzero `q` is finite, with no finiteness assumed; this is how a field given by `Nat.card K = q ^ 2`
is shown finite.

Mathlib's `Cardinal.sum` is the cardinal sum over an arbitrary index type; over a finite index
type it agrees with the `Finset` sum, as needed to read `rank_directSum` as a finite sum of ranks.

Mathlib counts the strictly increasing pairs of a finite linear order with
`Fintype.card_product_filter_lt`; `Fintype.natCard_subtype_lt` records the same count as a
`Nat.card`, as needed to count by `Nat.card` the entries above the diagonal of a matrix over a
ring.

* `Finite.eq_or_eq_of_card_le_two`: two distinct elements exhaust a finite type of
  cardinality at most two.
* `Fintype.sum_eq_add_of_natCard_le_two`: so a sum over such a type is the sum of the values at
  the two elements.

* `Nat.card_pi_eq_prod_of_card_eq_one`: `Nat.card (∀ i, X i) = ∏ i ∈ s, Nat.card (X i)` when every
  factor outside `s` has cardinality one.
* `Nat.card_sigma_eq_finsum`: `Nat.card (Σ i, β i) = ∑ᶠ i, Nat.card (β i)` for finite fibres, where
  both sides are `0` if infinitely many fibres are nonempty.
* `Nat.card_sigma_of_forall_card_eq`: `Nat.card (Sigma β) = d * Nat.card α` when every fibre has
  `Nat.card` equal to `d`, for arbitrary (possibly infinite) types, where `Nat.card` of an infinite
  type is `0`.
* `Nat.card_range_eq_card_range_of_comp_eq`: `Nat.card (Set.range f) = Nat.card (Set.range f')`
  when `e' ∘ f = f' ∘ e` with `e` surjective and `e'` injective on the range of `f`.
* `TauCeti.nonempty_pi_equiv_of_infinite`: for infinite `ι` and finite nonempty `κ`, the type
  `κ → ι` is equivalent to `ι`.
* `TauCeti.finite_iff_of_natCard_eq`: nonempty types with equal `Nat.card` are either both finite or
  both infinite.
* `TauCeti.finite_of_natCast_card_ne_zero`: a type whose cardinality has a nonzero cast in an
  additive monoid with one is finite, since `Nat.card` vanishes on infinite types.
* `TauCeti.isUnit_natCard_pi_iff`: the cardinality of a product `∀ i, X i` over a finite index
  type is a unit of a commutative semiring exactly when the cardinality of every factor is.
* `TauCeti.finite_of_natCard_eq_pow` and `TauCeti.one_lt_of_natCard_eq_pow`: a type `α` with
  `Nat.card α = q ^ k` for some `q ≠ 0` is finite, and if it is nontrivial then `1 < q`. Neither
  assumes `[Finite α]`.
* `Nat.Coprime.subsingleton_of_infinite`: if `Nat.card α` and `Nat.card β` are coprime and `α` is
  infinite, then `β` is a subsingleton.
* `Fintype.natCard_subtype_lt`: the strictly increasing pairs of a finite linear order `α` are
  `(Fintype.card α).choose 2` many, as a `Nat.card`.
* `Cardinal.sum_eq_finsetSum`: `Cardinal.sum f = ∑ i, f i` over a finite index type.
-/

public section

namespace Nat

/-- The cardinality of a product over an arbitrary index type is the product of the
cardinalities of the factors over a finite set `s`, when every factor outside `s` has exactly one
element. -/
theorem card_pi_eq_prod_of_card_eq_one {ι : Type*} {X : ι → Type*} (s : Finset ι)
    (hX : ∀ i ∉ s, Nat.card (X i) = 1) :
    Nat.card (∀ i, X i) = ∏ i ∈ s, Nat.card (X i) := by
  classical
  have h (i : {i // i ∉ s}) := Nat.card_eq_one_iff_unique.mp (hX i.val i.property)
  have (i : {i // i ∉ s}) : Subsingleton (X i) := (h i).1
  have (i : {i // i ∉ s}) : Nonempty (X i) := (h i).2
  rw [Nat.card_congr (Equiv.piEquivPiSubtypeProd (· ∈ s) X), Nat.card_prod,
    Nat.card_unique (α := ∀ i : {i // i ∉ s}, X i), mul_one, Nat.card_pi]
  exact Finset.prod_coe_sort s fun i ↦ Nat.card (X i)

/-- Two maps `f` and `f'` with `e' ∘ f = f' ∘ e`, where `e` is surjective and `e'` is injective
on the range of `f`, have ranges of the same cardinality. -/
theorem card_range_eq_card_range_of_comp_eq {α β γ δ : Type*} {f : α → β} {f' : γ → δ}
    {e : α → γ} {e' : β → δ} (he : Function.Surjective e) (he' : Set.InjOn e' (Set.range f))
    (h : e' ∘ f = f' ∘ e) :
    Nat.card (Set.range f) = Nat.card (Set.range f') := by
  rw [← he.range_comp f', ← h, Set.range_comp, Nat.card_image_of_injOn he']

end Nat

namespace TauCeti

end TauCeti

namespace Finite

end Finite

namespace Fintype

end Fintype

namespace Cardinal

universe u v

end Cardinal
