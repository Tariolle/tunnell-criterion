module

public import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.ModularForms.Identities
public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
public import TauCeti.NumberTheory.ModularForms.Degeneracy
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteProd
public import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Backport.Patch.Mathlib.Algebra.Order.Group.Cyclic
public import Backport.Patch.Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Endomorphism
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Backport.Patch.Mathlib.NumberTheory.LSeries.Dirichlet
public import Backport.Patch.Mathlib.NumberTheory.ModularForms.QExpansion
public import Backport.Patch.Mathlib.RingTheory.FractionalIdeal.Basic
public import Backport.Patch.Mathlib.RingTheory.Int.Basic
public import Backport.Patch.Mathlib.RingTheory.Trace.Basic
public import Backport.Patch.Mathlib.RingTheory.Valuation.ValuativeRel.Basic


/-!
-/

@[expose] public section

open UpperHalfPlane hiding I
open ModularForm Complex TauCeti Filter Function PowerSeries
open scoped MatrixGroups Real Pointwise Topology

namespace TauTrack

/-- The integer power series `A` represents the function `F` on the open unit disc. -/
def Rep (A : ℤ⟦X⟧) (F : ℂ → ℂ) : Prop :=
  ∀ q : ℂ, ‖q‖ < 1 → Summable (fun n ↦ ‖(A.coeff n : ℂ) * q ^ n‖) ∧
    ∑' n, (A.coeff n : ℂ) * q ^ n = F q

theorem Rep.mul {A B : ℤ⟦X⟧} {F G : ℂ → ℂ} (hA : Rep A F) (hB : Rep B G) :
    Rep (A * B) (fun q ↦ F q * G q) := by
  intro q hq
  obtain ⟨sA, eA⟩ := hA q hq
  obtain ⟨sB, eB⟩ := hB q hq
  have key : ∀ n, ((A * B).coeff n : ℂ) * q ^ n = ∑ kl ∈ Finset.antidiagonal n,
      ((A.coeff kl.1 : ℂ) * q ^ kl.1) * ((B.coeff kl.2 : ℂ) * q ^ kl.2) := by
    intro n
    rw [PowerSeries.coeff_mul]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    rw [← Finset.mem_antidiagonal.mp hkl, pow_add]
    ring
  refine ⟨?_, ?_⟩
  · simpa only [key] using summable_norm_sum_mul_antidiagonal_of_summable_norm sA sB
  · simp only [key]
    rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm sA sB, eA, eB]

theorem Rep.var : Rep (PowerSeries.X : ℤ⟦X⟧) (fun q ↦ q) := by
  intro q hq
  have h : ∀ n, (((PowerSeries.X : ℤ⟦X⟧).coeff n : ℤ) : ℂ) * q ^ n = if n = 1 then q else 0 := by
    intro n
    rw [PowerSeries.coeff_X]
    split_ifs with h <;> simp [h]
  simp only [h]
  refine ⟨?_, by simp⟩
  exact summable_of_ne_finset_zero (s := {1}) fun n hn ↦ by
    rw [Finset.mem_singleton] at hn
    simp [hn]

theorem coeff_pentagonalSeries_cast (n : ℕ) :
    (((pentagonalSeries ℤ).coeff n : ℤ) : ℂ) = (pentagonalSeries ℂ).coeff n := by
  by_cases hn : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := hn
    simp
  · simp [coeff_pentagonalSeries_eq_zero _ hn]

theorem Rep.euler : Rep (pentagonalSeries ℤ) (fun q ↦ ∏' n : ℕ, (1 - q ^ (n + 1))) := by
  intro q hq
  simp only [coeff_pentagonalSeries_cast]
  refine ⟨?_, ?_⟩
  · refine (summable_geometric_of_lt_one (norm_nonneg q) hq).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    by_cases hn : n ∈ Set.range pentagonal
    · obtain ⟨k, rfl⟩ := hn
      rw [coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow]
      simp
    · simp [coeff_pentagonalSeries_eq_zero ℂ hn]
  · rw [← eulerFunction_eq_tprod hq, eulerFunction_def]

end TauTrack
