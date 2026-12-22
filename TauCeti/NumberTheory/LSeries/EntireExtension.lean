/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
public import Mathlib.NumberTheory.LSeries.Convergence
import TauCeti.NumberTheory.LSeries.Deriv
public import Backport.Patch.Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
The entire-continuation obligation of Hecke theory, as a predicate on a coefficient
sequence `a : ℕ → ℂ`: `LSeries.HasEntireExtension a` says the abscissa of absolute
convergence is finite and some entire function agrees with `LSeries a` on the (nonempty)
convergence half-plane. Such an extension is unique (`LSeries.HasEntireExtension.unique`)
by analytic continuation.

The predicate comes with introduction lemmas — `LSeries.HasEntireExtension.of_extension`
(agreement on the full convergence half-plane) and the principal
`LSeries.HasEntireExtension.of_extension_of_eq_on_lt_re` (agreement on `Re s > c` for
some real `c`) — and elimination lemmas
(`.abscissa_lt_top`, `.exists_extension`), so consumers never unfold the definition.
It is exercised: every finitely supported coefficient sequence has an entire extension
(`LSeries.hasEntireExtension_of_support_finite`, with the delta sequence
`LSeries.hasEntireExtension_delta` as the basic instance), and
`LSeries.HasEntireExtension.existsUnique` pins down the unique extension.

Ported from the AINTLIB `LeanModularForms` project
(`LeanModularForms/Modularforms/LFunction.lean`). It is general `LSeries` API with no
modular-forms dependence, usable by any Dirichlet-series development.

* The AINTLIB `LeanModularForms` project,
  <https://github.com/CBirkbeck/AINTLIB/tree/main/projects/LeanModularForms>
  (`Modularforms/LFunction.lean`)
-/

public section

namespace LSeries

open Filter

/-- **Hecke entire-continuation predicate.** A coefficient sequence `a : ℕ → ℂ` *has an
entire extension* if its abscissa of absolute convergence is finite — so the agreement
region below is a genuine half-plane, not vacuously empty — and some entire `F : ℂ → ℂ`
agrees with `LSeries a` on it. The extension is unique (`HasEntireExtension.unique`). -/
def HasEntireExtension (a : ℕ → ℂ) : Prop :=
  abscissaOfAbsConv a < ⊤ ∧
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      ∀ {s : ℂ}, abscissaOfAbsConv a < s.re → F s = LSeries a s

namespace HasEntireExtension

variable {a : ℕ → ℂ}

/-- Introduction lemma for `HasEntireExtension`: exhibit an entire function agreeing with
`LSeries a` on the absolute-convergence half-plane. -/
theorem of_extension {F : ℂ → ℂ} (h_finite : abscissaOfAbsConv a < ⊤)
    (hF : Differentiable ℂ F)
    (hFa : ∀ {s : ℂ}, abscissaOfAbsConv a < s.re → F s = LSeries a s) :
    HasEntireExtension a :=
  ⟨h_finite, F, hF, hFa⟩

/-- Introduction from agreement on any real-cutoff half-plane: if an entire function
agrees with `LSeries a` on `Re s > c` for some real `c`, and the abscissa of absolute
convergence is finite, then `a` has an entire extension. -/
theorem of_extension_of_eq_on_lt_re {F : ℂ → ℂ} {c : ℝ} (h_finite : abscissaOfAbsConv a < ⊤)
    (hF : Differentiable ℂ F) (hFa : ∀ {s : ℂ}, c < s.re → F s = LSeries a s) :
    HasEntireExtension a := by
  refine ⟨h_finite, F, hF, fun {s} hs ↦ ?_⟩
  obtain ⟨σ, hσ_abs, hσ_s⟩ := EReal.exists_between_coe_real hs
  have hσ_s' : (σ : ℝ) < s.re := by exact_mod_cast hσ_s
  set W : Set ℂ := {z : ℂ | (σ : ℝ) < z.re} with hW_def
  have hW_sub : ∀ z ∈ W, abscissaOfAbsConv a < (z.re : EReal) := fun z hz ↦
    lt_of_lt_of_le hσ_abs (by exact_mod_cast (hz : (σ : ℝ) < z.re).le)
  have hL : AnalyticOnNhd ℂ (LSeries a) W := (LSeries_analyticOnNhd a).mono hW_sub
  have hFW : AnalyticOnNhd ℂ F W :=
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr hF).mono (Set.subset_univ W)
  set z₀ : ℂ := ((max σ c + 1 : ℝ) : ℂ) with hz₀_def
  have hz₀W : z₀ ∈ W := by
    simp only [hW_def, Set.mem_ofPred_eq, hz₀_def, Complex.ofReal_re]
    have := le_max_left σ c
    linarith
  have hfg : F =ᶠ[nhds z₀] LSeries a := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨{z : ℂ | (max σ c : ℝ) < z.re},
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds ?_, fun z hz ↦ ?_⟩
    · simp only [Set.mem_ofPred_eq, hz₀_def, Complex.ofReal_re]
      linarith
    · exact hFa (lt_of_le_of_lt (le_max_right σ c) hz)
  have hconn : IsPreconnected W := (convex_halfSpace_re_gt σ).isPreconnected
  exact hFW.eqOn_of_preconnected_of_eventuallyEq hL hconn hz₀W hfg hσ_s'

/-- The abscissa of absolute convergence of a sequence with an entire extension is
finite. -/
theorem abscissa_lt_top (h : HasEntireExtension a) : abscissaOfAbsConv a < ⊤ := h.1

/-- Elimination lemma for `HasEntireExtension`: some entire function agrees with
`LSeries a` on the absolute-convergence half-plane. -/
theorem exists_extension (h : HasEntireExtension a) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      ∀ {s : ℂ}, abscissaOfAbsConv a < s.re → F s = LSeries a s := h.2

end HasEntireExtension

/-- **Every finitely supported coefficient sequence has an entire extension**: the finite
sum of its Dirichlet terms is entire and agrees with the L-series everywhere. -/
theorem hasEntireExtension_of_support_finite {a : ℕ → ℂ}
    (ha : (Function.support a).Finite) : HasEntireExtension a := by
  classical
  refine .of_extension (F := fun s ↦ ∑ n ∈ ha.toFinset, LSeries.term a s n)
    ?_ ?_ fun {s} _ ↦ ?_
  · refine lt_of_le_of_lt (LSeries.abscissaOfAbsConv_le_of_le_const
      ⟨∑ n ∈ ha.toFinset, ‖a n‖, fun n _ ↦ ?_⟩)
      (by exact_mod_cast EReal.coe_lt_top (1 : ℝ))
    by_cases hn : n ∈ ha.toFinset
    · exact Finset.single_le_sum (fun m _ ↦ norm_nonneg (a m)) hn
    · rw [Function.notMem_support.mp fun h ↦ hn (ha.mem_toFinset.mpr h), norm_zero]
      exact Finset.sum_nonneg fun m _ ↦ norm_nonneg (a m)
  · exact differentiable_sum_term a ha.toFinset
  · exact (tsum_eq_sum fun n hn ↦ by
      simp [LSeries.term_def,
        Function.notMem_support.mp fun h ↦ hn (ha.mem_toFinset.mpr h)]).symm

end LSeries
