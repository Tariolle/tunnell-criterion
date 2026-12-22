/-
Copyright (c) 2026 The TauTrack contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import TauTrack.BSDBridge.Statements
import TauTrack.BSDBridge.LSeriesBridge

namespace TauTrack.BSDBridge

open Filter Topology WeierstrassCurve TauCeti
open TauTrack.BSDBridge.FormalConjectures

/-! ### 1. General BSD quotient and `StrongBSD` / `WeakBSD` bridges over `ℚ` -/

/-- Recover `analyticOrderAt F z = n` from `meromorphicOrderAt F z = n` for a function analytic at
`z`. -/
theorem analyticOrderAt_eq_natCast_of_meromorphicOrderAt_eq {F : ℂ → ℂ} {z : ℂ} {n : ℕ}
    (hF : AnalyticAt ℂ F z) (hord : meromorphicOrderAt F z = (n : ℤ)) :
    analyticOrderAt F z = (n : ℕ∞) := by
  rw [hF.meromorphicOrderAt_eq] at hord
  cases h : analyticOrderAt F z with
  | top =>
    rw [h] at hord
    exact absurd hord WithTop.top_ne_coe
  | coe m =>
    rw [h] at hord
    change ((m : ℤ) : WithTop ℤ) = ((n : ℤ) : WithTop ℤ) at hord
    have hmn : m = n := Int.natCast_inj.mp (WithTop.coe_inj.mp hord)
    exact congrArg Nat.cast hmn

/-- **Weak BSD converse over `ℚ`**: given an entire continuation of `L(E, s)`,
`FormalConjectures.WeakBSD E.toAffine` implies Tau Ceti's rank clause for every continuation `F` of
`L(E, s)` to an open connected domain `U` containing `1`. -/
theorem analyticOrderAt_eq_finrank_of_weakBSD (E : WeierstrassCurve ℚ)
    (hcont : ∃ F₀, LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F₀ Set.univ)
    (hWeak : FormalConjectures.WeakBSD E.toAffine) :
    ∀ ⦃F : ℂ → ℂ⦄ ⦃U : Set ℂ⦄,
      LSeries.IsContinuationOn ((↑) ∘ E.LFunction) F U → (1 : ℂ) ∈ U →
        analyticOrderAt F 1 = Module.finrank ℤ E.toAffine.Point := by
  obtain ⟨F₀, hF₀⟩ := hcont
  obtain ⟨L, hL, hordL⟩ := hWeak
  have hF₀_mero : FormalConjectures.HasMeromorphicContinuation E F₀ :=
    hasMeromorphicContinuation_of_isContinuationOn_univ hF₀
  have hordF₀_mero : meromorphicOrderAt F₀ 1 = (Module.finrank ℤ E.toAffine.Point : ℤ) :=
    (meromorphicOrderAt_congr (hF₀_mero.unique hL 1)).trans hordL
  have hordF₀ : analyticOrderAt F₀ 1 = Module.finrank ℤ E.toAffine.Point :=
    analyticOrderAt_eq_natCast_of_meromorphicOrderAt_eq
      (hF₀.analyticOnNhd 1 (Set.mem_univ 1)) hordF₀_mero
  intro F U hF h₁
  have hEq : F =ᶠ[𝓝 1] F₀ :=
    Filter.eventuallyEq_of_mem (hF.isOpen.mem_nhds h₁)
      (hF.eqOn_of_subset hF₀ (Set.subset_univ U))
  exact (analyticOrderAt_congr hEq).trans hordF₀

/-! ### 2. Unconditional weak & strong BSD for `11a1` (`curve11a2.baseChange ℚ`) -/

end TauTrack.BSDBridge
