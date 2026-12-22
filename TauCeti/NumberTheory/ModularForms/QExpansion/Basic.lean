/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.CuspFormSubmodule
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution
public import TauCeti.Analysis.Calculus.DSlope.Basic
public import TauCeti.Analysis.Complex.Periodic
import Mathlib.Order.Filter.Map
import Mathlib.Topology.Defs.Filter
public import Backport.Patch.Mathlib.Data.Nat.Squarefree
public import Backport.Patch.Mathlib.NumberTheory.ModularForms.QExpansion
public import Backport.Patch.Mathlib.RingTheory.Valuation.Basic


/-!
The `q`-expansion of modular forms for a determinant-one subgroup of `GL(2, ℝ)`, bundled as
a `ℂ`-linear map into power series, refining Mathlib's additive `ModularForm.qExpansionAddHom`.

Alongside it, the raw-function form of Mathlib's coefficient-uniqueness statement. Mathlib's
`UpperHalfPlane.qExpansion_coeff_unique` is stated for a bundled `f : F` with
`[FunLike F ℍ ℂ]`, and `ℍ → ℂ` carries no such instance, so an operator built as a plain
function on `ℍ` — every Hecke-style slash sum before it is packaged as a `ModularForm` — cannot
invoke it. The proof is Mathlib's, run through `UpperHalfPlane.hasFPowerSeriesOnBall_cuspFunction`,
which *is* stated for `{f : ℍ → ℂ}`, and through
`TauCeti.UpperHalfPlane.hasFPowerSeriesAt_cuspFunction`, the raw-function statement that the
`q`-expansion is the power series of an analytic cusp function at `0`, with
`qExpansionFormalMultilinearSeries` spelled out as `FormalMultilinearSeries.ofScalars` for the
same reason.

Alongside them, the `n`-th coefficient bundled as a `ℂ`-linear functional on *cusp* forms,
`CuspForm.qExpansionCoeffₗ` — the linear map above, composed with the inclusion of cusp forms
and with `PowerSeries.coeff n`. It is what a coefficient computation on a linear combination of
cusp forms is run through, and `CuspForm.qExpansion_injective` turns the resulting coefficient
identity back into an identity of cusp forms.

Alongside those, the effect of a `1 / d` translation on the `q`-powers a support condition
leaves alive: shifting the argument by `1 / d` scales the `n`-th `q`-power by a `d`-th root of
unity raised to `n`, so a coefficient function supported on the multiples of `d` does not see the
shift. That is what a `q`-support hypothesis is spent on when descending along `V_d`, and it is
stated here rather than at the descent because it mentions only coefficients, divisibility and
`Function.Periodic.qParam`.

Cusp functions of raw functions on `ℍ` are then compared off `q = 0`, where the cusp function is
just the function evaluated at the logarithm of `q`. There they commute with pointwise
operations, so meromorphy at `q = 0` is preserved by the field operations, twisting by `𝕢 ^ k`
multiplies the cusp function by `q ^ k`, and the `q`-expansion only depends on the cusp function
on a punctured neighbourhood of `0`. Constant functions have constant cusp functions, and for an
analytic cusp function the cusp function and the `q`-expansion of a power are the powers.

Finally, the `q`-parameter as a function on `ℍ`: it is periodic, its own `q`-expansion is `X`
(and that of its `m`-th power is `X ^ m`),
and a periodic function whose `q`-expansion has no constant term is asymptotic at `i∞` to its
`q`-coefficient times `q`.  These are what a function with a pole at the cusp, such as `j`, is
expanded through: one multiplies by `q` and divides the expansion of the product by `q`.

* `TauCeti.ModularForm.qExpansionLinearMap`.
* `ModularForm.qExpansion_zsmul` (at root, so dot notation on `ModularForm` elaborates): the
  `q`-expansion commutes with integer multiples.
* `TauCeti.UpperHalfPlane.hasFPowerSeriesAt_cuspFunction`: the `q`-expansion of a raw function
  is the power series of its cusp function at `0`.
* `TauCeti.UpperHalfPlane.qExpansion_coeff_unique`.
* `CuspForm.qExpansionCoeffₗ` (at root, so dot notation on `CuspForm` elaborates): the `n`-th
  coefficient as a `ℂ`-linear functional on cusp forms.
* `CuspForm.qExpansion_injective`: a cusp form is determined by its `q`-expansion.
* `ModularFormClass.coe_eq_of_qExpansion_eq`: modular forms for possibly different groups with the
  same `q`-expansion are the same function.
* `TauCeti.smul_qParam_pow_shift_eq`: a shift by `1 / d` fixes every `q`-power that a
  `d`-supported coefficient function leaves alive.
* `TauCeti.UpperHalfPlane.cuspFunction_map₂_eventuallyEq`,
  `TauCeti.UpperHalfPlane.cuspFunction_qParam_pow_mul_eventuallyEq` and
  `TauCeti.UpperHalfPlane.qExpansion_congr`: cusp functions off `q = 0`.
* `TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_mul` and its companions: meromorphy at `0`
  of cusp functions under the field operations.
* `TauCeti.UpperHalfPlane.cuspFunction_pow` and `TauCeti.UpperHalfPlane.qExpansion_pow`: powers of
  functions with analytic cusp functions.
* `TauCeti.UpperHalfPlane.qExpansion_qParam` and `TauCeti.UpperHalfPlane.qExpansion_qParam_pow`:
  the `q`-expansions of `q` and of its powers are `X` and its powers.
* `TauCeti.UpperHalfPlane.tendsto_div_qParam_atImInfty`: `f / q` tends to the `q`-coefficient of
  `f` when the constant coefficient vanishes.

* [Mathlib PR #39000](https://github.com/leanprover-community/mathlib4/pull/39000)
  (Chris Birkbeck) — the upstream draft this file ports onto the current Mathlib pin.
-/

public noncomputable section

open UpperHalfPlane
open scoped Manifold

namespace TauCeti

variable {h : ℝ}

/-- The `q`-expansion map as a `ℂ`-linear map to power series over `ℂ`, refining the additive
`ModularForm.qExpansionAddHom`. -/
def ModularForm.qExpansionLinearMap {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne]
    (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) (k : ℤ) :
    ModularForm Γ k →ₗ[ℂ] PowerSeries ℂ where
  toAddHom := (_root_.ModularForm.qExpansionAddHom hh hΓ k).toAddHom
  map_smul' a f := _root_.ModularForm.qExpansion_smul hh hΓ a f

@[simp]
lemma ModularForm.qExpansionLinearMap_apply {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne]
    (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) {k : ℤ} (f : ModularForm Γ k) :
    ModularForm.qExpansionLinearMap hh hΓ k f = qExpansion h f := by
  unfold ModularForm.qExpansionLinearMap
  rfl

/-- If the cusp function of a raw function `f` on `ℍ` is analytic at `0`, then the
`q`-expansion of `f` is its power series at `0`.

This is the raw-function form of the step Mathlib's `UpperHalfPlane.hasFPowerSeries_cuspFunction`
proves inline: `qExpansionFormalMultilinearSeries` needs `[FunLike F ℍ ℂ]`, so the series is
written as `FormalMultilinearSeries.ofScalars` of the coefficients. -/
lemma UpperHalfPlane.hasFPowerSeriesAt_cuspFunction {f : ℍ → ℂ}
    (hfanalytic : AnalyticAt ℂ (cuspFunction h f) 0) :
    HasFPowerSeriesAt (cuspFunction h f) (.ofScalars ℂ fun m ↦ (qExpansion h f).coeff m) 0 := by
  simpa [_root_.UpperHalfPlane.qExpansion_coeff, div_eq_mul_inv, mul_comm]
    using hfanalytic.hasFPowerSeriesAt

/-- **Uniqueness of `q`-expansion coefficients, for a raw function on `ℍ`.** If `f` is given by
a convergent expansion `f τ = ∑' m, c m * 𝕢 h τ ^ m` and its cusp function is analytic at `0`,
then the `c m` are the coefficients of `qExpansion h f`.

This is Mathlib's `UpperHalfPlane.qExpansion_coeff_unique` with the `[FunLike F ℍ ℂ]` bundling
removed: `ℍ → ℂ` has no `FunLike` instance, so the bundled statement does not apply to an
operator that is still a plain function. -/
lemma UpperHalfPlane.qExpansion_coeff_unique {f : ℍ → ℂ} {c : ℕ → ℂ} (hh : 0 < h)
    (hfanalytic : AnalyticAt ℂ (cuspFunction h f) 0)
    (hf : ∀ τ : ℍ, HasSum (fun m ↦ c m • Function.Periodic.qParam h τ ^ m) (f τ)) (m : ℕ) :
    c m = (qExpansion h f).coeff m := by
  have h1 := (_root_.UpperHalfPlane.hasFPowerSeriesOnBall_cuspFunction hh hfanalytic
    hf).hasFPowerSeriesAt
  simpa using congr_arg (FormalMultilinearSeries.coeff · m)
    (h1.eq_formalMultilinearSeries (hasFPowerSeriesAt_cuspFunction hfanalytic))

section CuspFunction

open Filter Topology

variable {f g : ℍ → ℂ}

/-- A cusp function which agrees off `q = 0` with a function continuous at `0` agrees with it
near `0`. -/
theorem UpperHalfPlane.cuspFunction_eventuallyEq_nhds_of_continuousAt {ψ : ℂ → ℂ}
    (hf : cuspFunction h f =ᶠ[𝓝[≠] 0] ψ) (hψ : ContinuousAt ψ 0) :
    cuspFunction h f =ᶠ[𝓝 0] ψ := by
  refine eventuallyEq_nhds_of_eventuallyEq_nhdsNE hf ?_
  simp only [cuspFunction]
  rw [Function.Periodic.cuspFunction_zero_eq_limUnder_nhds_ne]
  exact ((hψ.tendsto.mono_left nhdsWithin_le_nhds).congr' hf.symm).limUnder_eq

end CuspFunction

end TauCeti

end
