/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.GroupTheory.Index
public import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.Data.ZMod.FinEquiv
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Backport.Mathlib.RingTheory.ZMod.LocalRing
import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.GroupTheory.Coset.Fiber
public import Backport.Patch.Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.Data.Nat.Squarefree
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Backport.Patch.Mathlib.RingTheory.Int.Basic
public import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
A condition on `x : ZMod n` that only reads the reduction of `x` modulo a divisor of `n` can be
counted after reducing. This file records the two counting laws that result.

Reducing along a single divisor `m ∣ n` multiplies the count: the reduction `ZMod n → ZMod m`,
written here as `fun x ↦ (x.val : ZMod m)`, is a surjective additive homomorphism, so all of its
fibres have the same size and a condition pulled back along it holds proportionally often. The
identity is stated as `m * (count over ZMod n) = n * (count over ZMod m)`, which carries the same
information as a division by `m` without a quotient appearing.

Splitting a modulus into pairwise coprime factors multiplies the counts: conditions imposed on
the separate factors are independent, so the number of residues satisfying all of them is the
product of the individual counts. This is the Chinese remainder theorem `ZMod.prodEquivPi` in
counting form. In particular the number of roots modulo `n` of an integer polynomial is the product
of its numbers of roots modulo the prime powers exactly dividing `n`, by `ZMod.equivPi`.

For `n > 0`, sums over the residues modulo `n` of a function of the least nonnegative
representative are sums over `range n` (`ZMod.sum_val_eq_sum_range`, in
`TauCeti.Data.ZMod.FinEquiv`). For `n, m > 0` with `m ∣ n`, a function evaluated at the
representative divided by `n / m`, summed over the representatives that are multiples of `n / m`,
is the sum of that function over the representatives modulo `m` (`ZMod.sum_ite_dvd_val`). As a
special case of the first identity, the reciprocals of the representatives sum to the harmonic
number `H_{n-1}`; the residue `0` contributes `0⁻¹ = 0`.

* `ZMod.mul_card_filter_natCast_val`: counting a condition on the reduction modulo `m ∣ n`.
* `ZMod.sum_comp_natCast_val`: summing a function of the reduction modulo `m ∣ n`.
* `ZMod.sum_val_filter_castHom_eq_sum_range`: summing a function of the representatives over a
  fibre of the reduction `ZMod (k * m) → ZMod m`.
* `ZMod.sum_inv_val_eq_harmonic`: the reciprocals of the representatives sum to `H_{n-1}`, the
  residue `0` contributing `0⁻¹ = 0`.
* `ZMod.sum_inv_val_le_one_add_log`: a logarithmic bound for reciprocal representatives.
* `ZMod.sum_Ico_mul`: splitting an integer interval into complete residue blocks.
* `ZMod.sum_ite_dvd_val`: summing over the representatives that are multiples of `n / m`.
* `ZMod.card_filter_forall_natCast_val`: counting independent conditions on coprime factors.
* `ZMod.card_filter_range_forall_mem_primeFactors`: counting residue conditions at the primes of
  a squarefree modulus.
* `ZMod.natCard_aeval_eq_zero_eq_prod_primeFactors`: the number of roots of an integer polynomial
  modulo `n` is multiplicative over the prime-power factorization of `n`.
* `ZMod.natCard_aeval_eq_zero_eq_zero_of_dvd`: an integer polynomial with no roots modulo `m` has
  none modulo any multiple of `m`.
* `ZMod.card_filter_not_self_dvd_val`: the residues whose representative the modulus does not
  divide, the base case of such a count.
* `ZMod.card_filter_not_isUnit_prime_pow`: modulo a positive prime power `p ^ k`, exactly
  `p ^ (k - 1)` residues are not units, namely those reducing to zero modulo `p`.
-/

public section

open Finset

open scoped Function -- for the `on` notation in `Pairwise (Nat.Coprime on a)`

namespace ZMod

variable {m n : ℕ}

/-- **Summing a function of the reduction modulo a divisor.** For `m ∣ n`, a function of the
reduction modulo `m` summed over the residues modulo `n` is `n / m` times its sum over the residues
modulo `m`: every fibre of the reduction has `n / m` elements. -/
theorem sum_comp_natCast_val {M : Type*} [AddCommMonoid M] [NeZero m] [NeZero n] (hmn : m ∣ n)
    (f : ZMod m → M) : ∑ x : ZMod n, f (x.val : ZMod m) = (n / m) • ∑ y : ZMod m, f y := by
  have hφ : Function.Surjective (castHom hmn (ZMod m) : ZMod n →+ ZMod m) :=
    castHom_surjective hmn
  -- summing `1` along the reduction shows that its kernel has `n / m` elements
  have hker := AddMonoidHom.sum_comp_of_surjective _ hφ fun _ ↦ (1 : ℕ)
  simp only [sum_const, card_univ, ZMod.card, smul_eq_mul, mul_one] at hker
  simpa only [AddMonoidHom.coe_coe, castHom_apply, natCast_val,
    Nat.eq_div_of_mul_eq_left (NeZero.ne m) hker.symm] using
    AddMonoidHom.sum_comp_of_surjective _ hφ f

/-- Split a sum over an integer interval with endpoints divisible by the modulus into
complete residue blocks. The summand need not be periodic. -/
theorem sum_Ico_mul {A : Type*} [AddCommMonoid A] [NeZero n] (l u : ℤ) (f : ℤ → A) :
    ∑ z ∈ Ico l u, ∑ a : ZMod n, f ((a.val : ℤ) + n * z) =
      ∑ k ∈ Ico (n * l) (n * u), f k := by
  classical
  rw [← sum_product' (Ico l u) univ (fun z (a : ZMod n) ↦ f ((a.val : ℤ) + n * z))]
  refine sum_bij (fun p _ ↦ (p.2.val : ℤ) + n * p.1) ?_ ?_ ?_ (by intros; rfl)
  · rintro ⟨z, a⟩ hp
    have hz := mem_Ico.mp (mem_product.mp hp).1
    have ha := a.val_lt
    simp only [mem_Ico]
    constructor <;> nlinarith
  · rintro ⟨z, a⟩ _ ⟨w, b⟩ hq hab
    have hab' := congrArg (fun k : ℤ ↦ (k : ZMod n)) hab
    simp only [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_mul,
      ZMod.natCast_self, zero_mul, add_zero] at hab'
    subst b
    have hn : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have : z = w := mul_left_cancel₀ hn (add_left_cancel hab)
    simp [this]
  · intro k hk
    obtain ⟨z, hz⟩ := (ZMod.intCast_eq_iff n k (k : ZMod n)).mp rfl
    refine ⟨(z, k), mem_product.mpr ⟨?_, mem_univ _⟩, hz.symm⟩
    have ha := (k : ZMod n).val_lt
    have hk := mem_Ico.mp hk
    simp only [mem_Ico]
    constructor <;> nlinarith

/-- **Summing over the multiples of `n / m`.** For `m ∣ n`, the representatives modulo `n` that
are multiples of `n / m` are the `(n / m) y` with `y < m`, so a function of the quotient summed
over them is its sum over the residues modulo `m`. -/
theorem sum_ite_dvd_val {M : Type*} [AddCommMonoid M] [NeZero m] [NeZero n] (hmn : m ∣ n)
    (f : ℕ → M) :
    ∑ x : ZMod n, (if n / m ∣ x.val then f (x.val / (n / m)) else 0) = ∑ y : ZMod m, f y.val := by
  obtain ⟨L, rfl⟩ := hmn
  have hL : 0 < L := Nat.pos_of_mul_pos_left (NeZero.pos (m * L))
  rw [Nat.mul_div_cancel_left _ (NeZero.pos m),
    sum_val_eq_sum_range (fun i ↦ if L ∣ i then f (i / L) else 0), sum_val_eq_sum_range f,
    ← sum_filter, eq_comm]
  -- the multiples of `L` below `m * L` are the `q * L` with `q < m`
  refine sum_nbij' (· * L) (· / L) (fun q hq ↦ ?_) (fun i hi ↦ ?_)
    (fun q _ ↦ Nat.mul_div_cancel q hL) (fun i hi ↦ Nat.div_mul_cancel (mem_filter.mp hi).2)
    fun q _ ↦ congrArg f (Nat.mul_div_cancel q hL).symm
  · exact mem_filter.mpr
      ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_right (mem_range.mp hq) hL), dvd_mul_left L q⟩
  · exact mem_range.mpr (Nat.div_lt_of_lt_mul (mul_comm m L ▸ mem_range.mp (mem_filter.mp hi).1))

end ZMod
