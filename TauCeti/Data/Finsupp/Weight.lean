/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.Data.Finsupp.Fin
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Finsupp.Option
public import Mathlib.Data.Set.Card
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Finsupp.Order
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Fin
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Nat.Choose.Sum
public import Backport.Patch.Mathlib.Algebra.FreeMonoid.Basic
public import Backport.Patch.Mathlib.Data.Sym.Sym2
public import Backport.Patch.Mathlib.SetTheory.Cardinal.Finite


/-!
If every variable occurring in a monomial `f : σ →₀ ℕ` has weight at most `c`, then the weight
of `f` is at most `degree f • c`. With `c = -1` over `ℤ`, this says that a monomial all of whose
variables have negative weight has weight at most minus its total degree, which is how
negatively graded variables bound the degree of elements of powers of the ideal of the
variables.

The weight of a multiset multiplicity function is the sum of the weights of its entries.

Weights also respect scaling of the weight vector and decompose into contributions before, at,
and after a chosen coordinate in a linear order. These identities support comparisons between
lexicographic order and weighted degree.

On a product `ι × κ` of blocks indexed by `ι`, the weight given by the indicator of block `b`
sums the coefficients in that block. For natural-valued exponents, this is the degree in block `b`.
All the blocks of the second factor of `ι × κ` are read off at once from the vector-valued weight
`Pi.single l 1 : κ → R` of the coordinates in block `l`.
More generally, for a block map `b : σ → τ`, the indicator weight of the fibre over `h` is the value
at `h` of the pushforward `Finsupp.mapDomain b`.

* `Finsupp.weight_toFinsupp`: multiset multiplicities recover the sum of entry weights.
* `Finsupp.prod_pow_eq_pow_degree`: `∏ a ^ tᵢ = a ^ degree t`.
* `Finsupp.prod_pow_eq_prod_sigma`, `Finsupp.sum_nsmul_eq_sum_sigma`: expanding `s.prod (f · ^ ·)`
  (resp. `s.sum (· • f ·)`) over `s.support.sigma fun i ↦ Finset.range (s i)`.
* `Finsupp.card_sigma_range_eq_degree`: `#(s.support.sigma fun i ↦ Finset.range (s i)) = s.degree`.
* `Finsupp.degree_optionElim`: extending by `y` at `none` adds `y` to the degree.
* `Finsupp.degree_eq_zero_add_tail`, `Finsupp.degree_tail_of_apply_zero`,
  `Finsupp.unique_single_degree`: `degree α = α 0 + degree α.tail`, vanishing at `0` preserves
  degree under `tail`, and in one variable `γ = single default γ.degree`.
* `Finsupp.mapDomain_apply_eq_degree`: pushed forward to a type with a single element,
  a finitely supported function takes its degree as value.
* `Finsupp.prod_pow_sumElim`: splitting variables splits the weighted product into two factors.
* `Finsupp.prod_pow_optionElim`, `Finsupp.sum_nsmul_optionElim`: extending by `n` at `none`
  splits off the factor `c none ^ n` from the weighted product `∏ c i ^ (f.optionElim n) i`, and
  the summand `n • c none` from the weighted sum.
* `Finsupp.pow_degree_le_pow_degree_optionElim`: `a ^ degree f ≤ b ^ degree (f.optionElim m)`
  for `0 ≤ a ≤ b` and `1 ≤ b`.
* `Finsupp.weight_le_degree_nsmul`: if `w s ≤ c` for all `s`, then `weight w f ≤ degree f • c`.
* `Finsupp.weight_le_degree_nsmul_of_mem_support`: the same bound, assuming `w s ≤ c` only for
  the variables `s` occurring in `f`.
* `Finsupp.weight_le_degree_nsmul_of_monotone`: for monotone weights `w`, if every variable
  occurring in `f` is at most `i`, then `weight w f ≤ degree f • w i`.
* `Finsupp.weight_mono_of_nonneg`: if `∀ s, 0 ≤ w s`, then `weight w : (σ →₀ ℕ) → M` is
  monotone.
* `Finsupp.weight_nonneg`: if `∀ s, 0 ≤ w s`, then `0 ≤ weight w f` for every `f : σ →₀ ℕ`.
* `Finsupp.weight_filter_lt_add_smul_add_weight_filter_gt`: split a weight at a coordinate.
* `Finsupp.weight_smul_left`: scaling the weight vector scales the weight.
* `Finsupp.weight_comp_eq_apply_linearCombination`: the weight of `u` for the weights `f ∘ w` is
  `f (∑ i, u i • w i)`, for an additive map `f`.
* `Finsupp.weight_ite_fst_eq_sum`: the indicator weight of a block sums its coefficients; for
  natural-valued exponents, this is the degree in that block.
* `Finsupp.weight_pi_single_snd_apply`: the same for the blocks of the second factor, read off
  componentwise from the vector-valued weight `Pi.single l 1` of the coordinates in block `l`.
* `Finsupp.weight_ite_eq_mapDomain_apply`: the indicator weight of a fibre of `b : σ → τ` is the
  corresponding value of `Finsupp.mapDomain b`.
* `Finsupp.weight_ite_sumElim_eq_add_mapDomain_apply`: for the block map `Sum.elim id b` on
  `τ ⊕ σ`, the indicator weight of block `h` of `a.sumElim e` is `a h + e.mapDomain b h`.
* `Finsupp.natCast_weight_eq_of_support_subset`: on monomials supported in a finite set `s`, the
  weight `weight w` agrees with any additive functional on `s → ℤ` taking the value `w i` on the
  `i`-th coordinate vector.
* `Finsupp.finite_degree_eq`, `Finsupp.finite_degree_le`: in finitely many variables there are
  finitely many exponent vectors of each degree, and of degree at most `n`.
* `Finsupp.fintypeDegreeEq`: for a fintype of variables with decidable equality, the exponent
  vectors of degree `n` form a fintype, enumerated by `Finset.finsuppAntidiag`.
* `Finsupp.ncard_setOf_degree_eq`: in `d` variables there are `d.multichoose n` exponent vectors
  of degree `n`.
* `Finsupp.card_degree_le_eq_choose`: there are `(m + d choose d)` exponent vectors of degree at
  most `m` in `d` variables.
* `Finsupp.weight_vecCons_one`, `Finsupp.injOn_weight_vecCons_one`: the weight `![1, B]` sends
  `μ : Fin 2 →₀ ℕ` to `μ 0 + B * μ 1`, and is injective on the exponents with `μ 0 < B`.
* `Finsupp.single_mod_add_single_div`: for `μ 0 < B`, division with remainder by `B` recovers `μ`
  from `μ 0 + B * μ 1`.
* `Finsupp.injOn_weight_pow`: uniqueness of base-`B` digits; the weight `i ↦ B ^ i` on `Fin m`,
  `d ↦ ∑ i, d i * B ^ i`, is injective on the exponent vectors with entries `< B`.
* `Finsupp.finite_weightedStrip`: the weighted strip `{μ | μ 0 < B ∧ weight ![1, B] μ < N}` is
  finite. Polynomials in `Z = X 0` and `W = X 1` supported on it have `Z`-degree below `B`, which
  is the condition under which the power substitution `Z ↦ X, W ↦ X ^ B` is injective.
-/

public section

namespace Finsupp

/-- A product of powers of one fixed element `a`, with exponents given by `t`, is `a` raised to
the degree of `t`. -/
theorem prod_pow_eq_pow_degree {σ M : Type*} [CommMonoid M] (t : σ →₀ ℕ) (a : M) :
    (t.prod fun _ n ↦ a ^ n) = a ^ t.degree := by
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, degree_apply]

/-- In a single variable, any finitely supported function equals `single default γ.degree`. -/
theorem unique_single_degree {σ M : Type*} [Unique σ] [AddCommMonoid M] (γ : σ →₀ M) :
    γ = single default γ.degree := by
  have h := congrArg degree (unique_single γ)
  rw [degree_single] at h
  rw [h]
  exact unique_single γ

end Finsupp

namespace Finsupp

variable {σ M : Type*} [AddCommMonoid M] [Preorder M] [AddLeftMono M]

end Finsupp

namespace Finsupp

variable {σ M : Type*}

end Finsupp

namespace Finsupp

end Finsupp

namespace Finsupp

end Finsupp

namespace Finsupp

end Finsupp

namespace Finsupp

end Finsupp

namespace Finsupp

end Finsupp

namespace Finsupp

end Finsupp
