/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import TauCeti.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Data.Nat.Dist
import TauCeti.Data.ZMod.FinEquiv
public import Backport.Patch.Mathlib.Algebra.Ring.GeomSum
public import Backport.Patch.Mathlib.Algebra.Ring.Subsemiring.Basic
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
This file supplements Mathlib's results on infinite sums over `ℕ` and `ℤ` with a reindexing
lemma for an integer-indexed family whose support is bounded below, with reindexing lemmas for
the tails `∑_{m > n} f m` of a family indexed by the natural numbers, with the splitting of a
summable integer-indexed family into its residue classes modulo `M`, and with the grouping of an
integer-indexed sum, or of a product or sum indexed by the natural numbers, into blocks of `M`
consecutive terms. It also turns convergent series over `ℕ` into limits of the partial sums
`∑_{a < j ≤ 0} f j` and `∑_{0 < j ≤ b} f j` of an integer-indexed family, and combines these into
the two-sided partial sums `∑_{a < j ≤ b} f j`.

* `TauCeti.hasSum_int_iff_natCast_sub`: reindex a family supported in `[-k, ∞)` by `n ↦ n - k`.
* `TauCeti.hasSum_mul_zpow_natCast_sub_iff`: move an integer-power shift between the summands and
  their sum.
* `TauCeti.tsum_Ioi_eq_tsum_nat_add`: the tail `∑_{m > n} f m` is the sum of the family shifted
  by `n + 1`.
* `Summable.tsum_Ioi_eq_add`: the tail `∑_{m > n} f m` splits off its first term `f (n + 1)`,
  in any topological monoid.
* `TauCeti.tsum_int_eq_sum_fin_tsum`: a summable family on `ℤ` sums to the sum over the residues
  `r < M` of its sums over the classes `qM + r`.
* `Summable.tsum_int_eq_sum_zmod_tsum`: the same split indexed by `ZMod M` via `ZMod.finEquiv`.
* `HasSum.sum_fin_mul_add`: a family on `ℤ` has the same sum as its sums over the blocks
  `qM + r`, `r < M`.
* `HasSum.sum_zmod_val_sub`: the same, with the blocks `a - N y` indexed by the least
  nonnegative representatives `a` of the residues modulo `N`.
* `HasProd.prod_fin_mul_add_nat`, `HasSum.sum_fin_mul_add_nat`: the grouping of
  `HasSum.sum_fin_mul_add` into blocks `qM + r`, `r < M`, for a product or sum over the natural
  numbers.
* `HasSum.tendsto_sum_Ioc_atBot`, `HasSum.tendsto_sum_Ioc_atTop`: if `∑ₖ f (-k)`, respectively
  `∑ₖ f (k + 1)`, converges over `k ∈ ℕ`, then the partial sums `∑_{a < j ≤ 0} f j` converge as
  `a → -∞`, respectively `∑_{0 < j ≤ b} f j` as `b → ∞`, to the same sum.
* `Filter.Tendsto.sum_Ioc_prod_atBot_atTop`: if the partial sums `∑_{a < j ≤ 0} f j` and
  `∑_{0 < j ≤ b} f j` converge, then so do the two-sided partial sums `∑_{a < j ≤ b} f j`, as
  `a → -∞` and `b → ∞`, to the sum of the two limits.
-/

public section

namespace TauCeti

/-- **A sum over the integers splits into its residue classes modulo `M`**: for a summable family,
`∑ n, f n = ∑_{r < M} ∑ q, f (q * M + r)`. -/
theorem tsum_int_eq_sum_fin_tsum {E : Type*} [AddCommGroup E] [UniformSpace E]
    [IsUniformAddGroup E] [CompleteSpace E] [T0Space E] {f : ℤ → E} (hf : Summable f) (M : ℕ)
    [NeZero M] :
    ∑' n, f n = ∑ r : Fin M, ∑' q : ℤ, f (q * M + r) := by
  have hs : Summable (f ∘ (Int.divModEquiv M).symm) := (Equiv.summable_iff _).2 hf
  have h := hs.tsum_prod' fun _ ↦ .of_finite
  simp only [Function.comp_apply, tsum_fintype, Int.divModEquiv_symm_apply] at h
  rw [← (Int.divModEquiv M).symm.tsum_eq f]
  simp only [Int.divModEquiv_symm_apply]
  rw [h]
  refine Summable.tsum_finsetSum fun r _ ↦ hf.comp_injective fun a b h ↦ ?_
  simpa [NeZero.ne M] using h

end TauCeti

/-- **A sum over the integers grouped into blocks of `M` consecutive terms**: if `f` has sum `s`,
then so does the family of block sums `q ↦ ∑_{r < M} f (q * M + r)`. -/
theorem HasSum.sum_fin_mul_add {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {f : ℤ → E} {s : E} (hf : HasSum f s) (M : ℕ)
    [NeZero M] : HasSum (fun q : ℤ ↦ ∑ r : Fin M, f (q * M + r)) s := by
  simpa [Function.comp_def] using
    ((Int.divModEquiv M).symm.hasSum_iff.mpr hf).sum_fiberwise_of_fintype

/-- **A sum over the integers grouped into blocks of `N` consecutive terms**: if `f` has sum `s`,
then so does the family of block sums `y ↦ ∑_a f (a - N y)`, where `a` runs over the least
nonnegative representatives of the residues modulo `N`. -/
theorem HasSum.sum_zmod_val_sub {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {f : ℤ → E} {s : E} (hf : HasSum f s) (N : ℕ)
    [NeZero N] : HasSum (fun y : ℤ ↦ ∑ a : ZMod N, f ((a.val : ℤ) - N * y)) s := by
  have hbij : Function.Bijective fun r : Fin N ↦ ((r : ℕ) : ZMod N) :=
    (Fintype.bijective_iff_surjective_and_card _).mpr
      ⟨fun j ↦ ⟨⟨j.val, j.val_lt⟩, by simp⟩, by simp [ZMod.card]⟩
  refine ((Equiv.neg ℤ).hasSum_iff.mpr (hf.sum_fin_mul_add N)).congr_fun fun y ↦ ?_
  rw [Function.comp_apply, Equiv.neg_apply,
    ← Fintype.sum_bijective _ hbij (fun r : Fin N ↦ _) _ fun _ ↦ rfl]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [ZMod.val_cast_of_lt r.isLt]
  rw [sub_eq_neg_add, neg_mul, mul_comm]

section PartialSums

open Filter Topology

variable {M : Type*} [AddCommMonoid M] [TopologicalSpace M] {f : ℤ → M}

end PartialSums
