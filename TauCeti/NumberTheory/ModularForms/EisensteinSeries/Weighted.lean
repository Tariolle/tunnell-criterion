/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic
import Mathlib.NumberTheory.ModularForms.Identities
import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
public import Backport.Patch.Mathlib.Analysis.Analytic.Order
public import Backport.Patch.Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.FieldTheory.Galois.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Projectivization.Basic
public import Backport.Patch.Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Backport.Patch.Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Backport.Patch.Mathlib.NumberTheory.ModularForms.SlashActions
public import Backport.Patch.Mathlib.RingTheory.Localization.NumDen
public import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
For a level `N`, a weight `k` and a function `W : (Fin 2 → ZMod N) → ℂ`, the series
`∑_{v ∈ ℤ²} W(v mod N) · (v₀ z + v₁)^(-k)`.

Mathlib's `eisensteinSeries` sums over the *coprime* pairs in one residue class. The Eisenstein
series with character of Diamond–Shurman §4.5 are instead built from the sums
`G_k^{a}(z) = ∑_{v ≡ a mod N} (v₀ z + v₁)^(-k)` over *all* pairs in a residue class, weighted by
character values; every such combination is the series of this file for a suitable `W`
(`G_k^{a}` itself is the indicator function of `a`). Allowing an arbitrary weight keeps the
analytic input in one place.

For `3 ≤ k` the series converges absolutely and locally uniformly, and slashing by
`γ ∈ SL(2, ℤ)` only changes the weight, to `a ↦ W (a ᵥ* γ⁻¹)`
(`weightedEisensteinSeries_slash_apply`). Hence the series is a modular form of level `Γ(N)`
(`weightedEisensteinSeriesMF`); the character is then read off from the transformation of the
weight under `Γ₀(N)`.

* `TauCeti.EisensteinSeries.weightedEisensteinSeries`: the weighted series, as a function.
* `TauCeti.EisensteinSeries.weightedEisensteinSeriesSIF`: it is slash invariant of level `Γ(N)`.
* `TauCeti.EisensteinSeries.weightedEisensteinSeriesMF`: for `3 ≤ k`, a modular form of level
  `Γ(N)`.

* `TauCeti.EisensteinSeries.weightedEisensteinSeries_slash_apply`: the slash action on the series.
* `TauCeti.EisensteinSeries.weightedEisensteinSeries_eq_tsum_eisensteinSeries`: the series in
  terms of Mathlib's coprime-pair `eisensteinSeries`, through the `gammaSet` decomposition by gcd
  and residue class.
* `TauCeti.EisensteinSeries.weightedEisensteinSeries_smul`,
  `TauCeti.EisensteinSeries.weightedEisensteinSeries_add`: linearity in the weight.

* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005], §4.2, §4.5.
* The uniform-convergence argument follows Mathlib's
  `EisensteinSeries.eisensteinSeries_tendstoLocallyUniformly` (Chris Birkbeck and David Loeffler),
  while the holomorphy and boundedness arguments follow
  `EisensteinSeries.eisensteinSeriesSIF_mdifferentiable` and
  `EisensteinSeries.isBoundedAtImInfty_eisensteinSeriesSIF` (Chris Birkbeck), with the sum over
  a coprime residue class replaced by a sum over all pairs with bounded weights.
-/

public section

noncomputable section

open ModularForm UpperHalfPlane Matrix CongruenceSubgroup Complex Filter Set
open EisensteinSeries

open scoped MatrixGroups Topology Manifold

namespace TauCeti.EisensteinSeries

variable {N : ℕ} (W : (Fin 2 → ZMod N) → ℂ) (k : ℤ)

/-- Reduction modulo `N` commutes with right multiplication by `γ ∈ SL(2, ℤ)`. -/
lemma intCast_comp_vecMul (v : Fin 2 → ℤ) (γ : SL(2, ℤ)) :
    ((↑) : ℤ → ZMod N) ∘ (v ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) =
      ((↑) ∘ v) ᵥ* ((γ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) := by
  ext i
  simp [vecMul, dotProduct]

/-! ### Analytic properties -/

variable [NeZero N]

variable {k}

end TauCeti.EisensteinSeries
