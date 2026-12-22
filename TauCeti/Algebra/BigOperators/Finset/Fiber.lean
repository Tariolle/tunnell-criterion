/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Backport.Patch.Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Backport.Patch.Mathlib.Algebra.Ring.Parity
public import Backport.Patch.Mathlib.Order.Fin.Basic


/-!
A sum (or product) over a finite type can be taken fibrewise along any map out of it: sum over
the values the map actually takes, and within each value over the indices sent there.

Mathlib's `Fintype.sum_fiberwise` says this with the outer sum ranging over the whole codomain,
which needs the codomain finite. The version here indexes the outer sum by the *image* instead,
so it applies to a map into an arbitrary type — the situation whenever the codomain is a
quotient or a subtype with no finiteness available.

Regrouping along the coordinate projections of a finite dependent product turns a sum whose
summand is weighted by a sum of coordinate functions into a sum of one-coordinate sums against
the fibrewise masses; this is the algebraic core of multi-marginal linear programming.

Fibres over values the map does not take are empty, so a property holding at `0` (or `1`) and
for the fibre sums over the range holds for the fibre sum over every value of the codomain.

* `TauCeti.prod_eq_prod_image_fiber`, `TauCeti.sum_eq_sum_image_fiber`: `∏ i, F i` is the
  product, over the values `g` takes, of the products of `F` over the fibres of `g`.
* `Equiv.prod_fiber_eq`, `Equiv.sum_fiber_eq`: taking a product or sum over a fibre of an
  equivalence selects its unique term.
* `TauCeti.prod_pow_card_filter_eq_prod_comp`, `TauCeti.sum_card_filter_nsmul_eq_sum_comp`: for
  `g` mapping `s` into `t`, `∏ i ∈ s, f (g i)` is the product over `j ∈ t` of `f j` raised to the
  size of the fibre of `g` over `j`.
* `TauCeti.sum_sum_eval_mul`: summing `(∑ i, φ i (z i)) * f z` over a finite dependent product
  regroups, coordinate by coordinate, into `∑ i, ∑ a, φ i a * ∑ z with z i = a, f z`.
* `TauCeti.prod_filter_eq_apply_of_injective`, `TauCeti.sum_filter_eq_apply_of_injective`: along
  an injective map the fibre product (sum) at the value of `j` is just `F j`.
* `TauCeti.lt_sum_filter_eq_apply_of_injective`: a strict lower bound for `F` bounds every fibre
  sum of an injective map.
* `TauCeti.forall_prod_filter_eq_of_forall_apply`,
  `TauCeti.forall_sum_filter_eq_of_forall_apply`: a property holding at the unit and at fibre
  products over the range holds at every fibre product; for instance a lower bound `c ≤ 0` on
  the fibre sums over the range bounds every fibre sum.
* `Finset.card_filter_apply_eq_sum_card_filter`: counting elements `e ∈ s` satisfying `P (f e) e`
  splits fiberwise along `f` over any `t` containing the relevant image values.
* `Finset.sum_sum_ite_eq_sum_card_filter_sq`: the ordered pairs of elements of `s` with the same
  image under `f` number `∑_a m_a²`, where `m_a` is the number of elements of `s` that `f` sends
  to `a` and `a` ranges over any finite set that contains the image of `s`.
-/

public section

namespace TauCeti

open Finset

/-- **A finite product is the product over the values actually taken of the products over their
fibres.** Multiplying `F` over all of `ι` is multiplying, over each `k` in the image of `g`, the
contribution of the indices `g` sends to `k`.

The outer index is `Finset.univ.image g` rather than all of `κ`, so no finiteness of `κ` is
needed; that is the difference from `Fintype.prod_fiberwise`. -/
@[to_additive /-- **A finite sum is the sum over the values actually taken of the sums over their
fibres.** Summing `F` over all of `ι` is summing, over each `k` in the image of `g`, the
contribution of the indices `g` sends to `k`.

The outer index is `Finset.univ.image g` rather than all of `κ`, so no finiteness of `κ` is
needed; that is the difference from `Fintype.sum_fiberwise`. -/]
theorem prod_eq_prod_image_fiber {ι κ M : Type*} [Fintype ι] [DecidableEq κ] [CommMonoid M]
    (g : ι → κ) (F : ι → M) :
    ∏ i, F i = ∏ k ∈ univ.image g, ∏ i : {i // g i = k}, F i := by
  rw [← prod_fiberwise_of_maps_to (g := g) fun i _ ↦ mem_image_of_mem _ (mem_univ i)]
  exact prod_congr rfl fun k _ ↦ prod_subtype _ (by simp) _

end TauCeti
