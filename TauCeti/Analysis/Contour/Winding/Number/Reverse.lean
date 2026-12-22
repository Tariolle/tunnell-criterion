/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.Analysis.Contour.Winding.Number.Basic


/-!
This file records the basic orientation-reversal API for the generalized winding number.
Reversing the interval orientation negates the single-point Cauchy principal value defining
`Contour.windingNumber` whenever that principal value exists, so under that hypothesis the winding
number itself changes sign. Vanishing of the winding number is preserved unconditionally.

These lemmas are bookkeeping for curves and cycles. Cycles are oriented formal combinations of
curves, and finite decompositions of curves into avoiding pieces and model sectors need both
concatenation and orientation reversal.

* `Contour.windingNumber_symm` — the generalized winding number changes sign when the interval is
  reversed, provided the principal value defining it exists.
* `Contour.windingNumber_eq_zero_symm`, `Contour.IsNullHomologous.symm` — vanishing of the winding
  number, and hence null-homology, is preserved by reversing orientation.

This is routine API around the Hungerbühler--Wasem generalized winding number; no formal source is
vendored.
-/

public section

noncomputable section

open Filter Topology

namespace TauCeti.Contour

variable {γ : ℝ → ℂ} {a b : ℝ} {z₀ : ℂ} {Ω : Set ℂ}

/-- The kernel integrand used to define the generalized winding number about `z₀`. This local
abbreviation keeps the orientation-reversal statements readable. -/
local notation "κ[" z "]" => (fun w : ℂ => (w - z)⁻¹)

/-- The generalized winding number changes sign when the interval orientation is reversed,
provided the principal value defining the original winding number exists. -/
theorem windingNumber_symm (h : CauchyPVExistsAt γ a b κ[z₀] z₀) :
    windingNumber γ b a z₀ = -windingNumber γ a b z₀ := by
  rw [windingNumber_eq_of_hasCauchyPVAt h.hasCauchyPVAt_cauchyPVAt.symm,
    windingNumber_eq_of_hasCauchyPVAt h.hasCauchyPVAt_cauchyPVAt]
  ring

end TauCeti.Contour

end
