/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.CuspFormSubmodule
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.Translation
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Algebra.Module.ZLattice.Summable
public import Backport.Patch.Mathlib.Data.Nat.Squarefree
public import Backport.Patch.Mathlib.NumberTheory.ModularForms.QExpansion


/-!
Let `L` be a discrete subgroup of a finite-dimensional real normed space `E`. This file studies
the theta series `Θ_L(τ) = ∑_{v ∈ L} exp (π i ‖v‖² τ)` and the theta series
`θ_{γ+L}(τ) = ∑_{v ∈ L} exp (π i ‖γ + v‖² τ)` of a translate as `im τ → ∞`, and on the imaginary
axis.

The term of index `v` has norm `exp (-π ‖γ + v‖² im τ)`. On a half-plane `{τ | y ≤ im τ}`,
`0 < y`, the terms are therefore dominated by the summable Gaussian `exp (-π y ‖γ + v‖²)`, so the
series are bounded at `i∞`; and as `im τ → ∞` every term tends to `0`, except the term of the
vector `v = -γ`, which is constantly `1` and exists only when `γ ∈ L`. By dominated convergence,
`Θ_L(τ) → 1`, while `θ_{γ+L}(τ) → 0` for `γ ∉ L`. Together with holomorphy and periodicity this
identifies the constant term of the `q`-expansion of `Θ_L`: it is `1`, in `q = exp (2 π i τ)` for
an even lattice and in `exp (π i τ)` for an integral one. It also shows that `Θ_L` is never a cusp
form, for any group having `∞` as a cusp.

On the imaginary axis `τ = i y` every term is the positive real number `exp (-π y ‖γ + v‖²)`, so
`θ_{γ+L}(i y)` is a positive real number and `Θ_L(i y) ≥ 1`. In particular `Θ_L` does not vanish
there; this is the nonvanishing used to show that the rank of an even unimodular lattice is
divisible by `8`. Splitting a discrete subgroup `L` into the cosets of `M ≤ L` further shows that
`θ_{γ+M}(i y) ≤ θ_{γ+L}(i y)` and `Θ_M(i y) ≤ Θ_L(i y)` on real parts, with equality if and only
if `M = L`. In particular the theta series `θ_{γ+M}` and `θ_{γ+L}` (and `Θ_M` and `Θ_L`) are
equal as functions if and only if `M = L`.

* `ZLattice.tendsto_tsum_mul_thetaTerm_atImInfty`: a theta sum weighted by coefficients of norm at
  most `1` tends at `i∞` to the sum of the weights of the vectors `v ∈ L` with `γ + v = 0`.
* `ZLattice.isBoundedAtImInfty_thetaCoset`, `ZLattice.isBoundedAtImInfty_thetaSeries`: the theta
  series are bounded at `i∞`.
* `ZLattice.tendsto_thetaSeries_atImInfty`, `ZLattice.valueAtInfty_thetaSeries`: `Θ_L(τ) → 1` as
  `im τ → ∞`.
* `ZLattice.not_isZeroAtImInfty_thetaSeries`, `ZLattice.coe_ne_thetaSeries`,
  `ZLattice.not_isCuspForm_of_coe_eq_thetaSeries`: `Θ_L` does not vanish at `∞`, so it is not a
  cusp form on any group having `∞` as a cusp.
* `ZLattice.isZeroAtImInfty_thetaCoset`: `θ_{γ+L}(τ) → 0` as `im τ → ∞` when `γ ∉ L`.
* `ZLattice.IsEven.qExpansion_thetaSeries_coeff_zero`: for even `L` the constant term of the
  `q`-expansion of `Θ_L` is `1`; `ZLattice.IsIntegral.qExpansion_two_thetaSeries_coeff_zero` is
  the same statement in `exp (π i τ)` for integral `L`.
* `ZLattice.thetaCoset_eq_ofReal_of_re_eq_zero`, `ZLattice.thetaSeries_eq_ofReal_of_re_eq_zero`,
  `ZLattice.re_thetaCoset_pos`, `ZLattice.one_le_re_thetaSeries`, `ZLattice.thetaSeries_ne_zero`,
  `ZLattice.ne_zero_of_coe_eq_thetaSeries`: on the imaginary axis `θ_{γ+L}` and `Θ_L` are real and
  positive and `Θ_L ≥ 1`, so `Θ_L` and any bundled form with underlying function `Θ_L` are nonzero.
* `ZLattice.re_thetaCoset_mono`, `ZLattice.re_thetaCoset_lt_of_lt`,
  `ZLattice.re_thetaSeries_mono`, `ZLattice.re_thetaSeries_lt_of_lt`,
  `ZLattice.thetaCoset_eq_iff_eq_of_le_of_re_eq_zero`,
  `ZLattice.thetaSeries_eq_iff_eq_of_le_of_re_eq_zero`: for a subgroup `M ≤ L` of a discrete `L`,
  on the imaginary axis `θ_{γ+M} ≤ θ_{γ+L}` and `Θ_M ≤ Θ_L` on real parts, with equality if and
  only if `M = L`.
* `ZLattice.thetaCoset_eq_iff_of_le`, `ZLattice.thetaSeries_eq_iff_of_le`,
  `ZLattice.thetaSeries_ne_of_lt`: for `M ≤ L` with `L` discrete, `θ_{γ+M} = θ_{γ+L}` and
  `Θ_M = Θ_L` as functions on `ℍ` if and only if `M = L`.

* J.-P. Serre, *A Course in Arithmetic*, Ch. VII §6.
* W. Ebeling, *Lattices and Codes*, Ch. 2.
-/

public section

open Complex Filter Topology
open UpperHalfPlane (atImInfty IsBoundedAtImInfty IsZeroAtImInfty valueAtInfty qExpansion
  ofComplex)
open scoped Real UpperHalfPlane

namespace ZLattice

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (L : Submodule ℤ E) [DiscreteTopology L]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L] in
/-- On the half-plane `{τ | y ≤ im τ}`, the theta series of `γ + L` is bounded in norm
by `∑_{v ∈ L} exp (-π y ‖γ + v‖²)`, its value at `i y`, provided this Gaussian sum converges (it
does for a discrete `L`, by `summable_exp_neg_mul_norm_add_sq`). -/
theorem norm_thetaCoset_le (γ : E) {y : ℝ}
    (hs : Summable fun v : L => Real.exp (-(π * y) * ‖γ + (v : E)‖ ^ 2)) {τ : ℍ}
    (hτ : y ≤ τ.im) :
    ‖thetaCoset L γ τ‖ ≤ ∑' v : L, Real.exp (-(π * y) * ‖γ + (v : E)‖ ^ 2) := by
  rw [thetaCoset_apply]
  exact tsum_of_norm_bounded hs.hasSum
    fun _ => norm_exp_pi_mul_I_mul_ofReal_mul_le (by positivity) hτ

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L] in
/-- The theta series of a translate of a subgroup is bounded at `i∞`. -/
theorem isBoundedAtImInfty_thetaCoset (γ : E) : IsBoundedAtImInfty (thetaCoset L γ) := by
  by_cases h : ∃ y : ℝ, 0 < y ∧ Summable fun v : L => Real.exp (-(π * y) * ‖γ + (v : E)‖ ^ 2)
  · obtain ⟨y, _, hs⟩ := h
    exact UpperHalfPlane.isBoundedAtImInfty_iff.mpr
      ⟨_, y, fun _ hτ => norm_thetaCoset_le L γ hs hτ⟩
  · rw [thetaCoset_eq_zero_of_forall_not_summable L γ fun y hy hs => h ⟨y, hy, hs⟩]
    exact UpperHalfPlane.isBoundedAtImInfty_iff.mpr ⟨0, 0, fun _ _ => by simp⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L] in
open Classical in
/-- **Weighted theta sums at `i∞`.** For weights `w v` of norm at most `1`, the weighted theta
sum `∑_{v ∈ L} w v exp (π i ‖γ + v‖² τ)` tends at `i∞` to the sum of the weights of the vectors
`v ∈ L` with `γ + v = 0`, by dominated convergence: the term of such a `v` is constantly `w v`,
and every other term tends to `0`. The Gaussian sum `∑_{v ∈ L} exp (-π y ‖γ + v‖²)` has to
converge for some `y`, as it does for a discrete `L`, by `summable_exp_neg_mul_norm_add_sq`. -/
theorem tendsto_tsum_mul_thetaTerm_atImInfty (γ : E) (w : L → ℂ) (hw : ∀ v, ‖w v‖ ≤ 1)
    {y : ℝ} (hs : Summable fun v : L => Real.exp (-(π * y) * ‖γ + (v : E)‖ ^ 2)) :
    Tendsto (fun τ : ℍ => ∑' v : L, w v * cexp (π * I * (‖γ + (v : E)‖ ^ 2 : ℝ) * τ))
      atImInfty (𝓝 (∑' v : L, if γ + (v : E) = 0 then w v else 0)) := by
  refine tendsto_tsum_of_dominated_convergence hs (fun v => ?_) ?_
  · split_ifs with hv
    · simp [hv]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _)
      (fun τ => (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hw v))) ?_
    simp_rw [norm_exp_pi_mul_I_mul_ofReal_mul, UpperHalfPlane.coe_im]
    exact Real.tendsto_exp_atBot.comp <|
      (tendsto_comap : Tendsto UpperHalfPlane.im atImInfty atTop).const_mul_atTop_of_neg
        (neg_lt_zero.mpr (mul_pos Real.pi_pos (pow_pos (norm_pos_iff.mpr hv) 2)))
  · filter_upwards [(UpperHalfPlane.atImInfty_mem {τ : ℍ | y ≤ τ.im}).mpr ⟨y, fun _ h => h⟩]
      with τ hτ v
    exact (norm_mul_le _ _).trans <| (mul_le_of_le_one_left (norm_nonneg _) (hw v)).trans <|
      norm_exp_pi_mul_I_mul_ofReal_mul_le (by positivity) hτ

end Normed

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Submodule ℤ E} [DiscreteTopology L]

end InnerProduct

section ImaginaryAxis

variable {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E)

/-- On the imaginary axis the theta series of `γ + L` is real:
`θ_{γ+L}(i y) = ∑_{v ∈ L} exp (-π y ‖γ + v‖²)`. -/
theorem thetaCoset_eq_ofReal_of_re_eq_zero (γ : E) {τ : ℍ} (hτ : τ.re = 0) :
    thetaCoset L γ τ = ((∑' v : L, Real.exp (-(π * τ.im) * ‖γ + (v : E)‖ ^ 2) : ℝ) : ℂ) := by
  have hτ' : (τ : ℂ) = τ.im * I := Complex.ext (by simp [hτ]) (by simp)
  rw [thetaCoset_apply, ofReal_tsum]
  refine tsum_congr fun v => ?_
  rw [hτ', ofReal_exp]
  congr 1
  push_cast
  linear_combination (π * ‖γ + (v : E)‖ ^ 2 * τ.im : ℂ) * I_sq

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [DiscreteTopology L]

/-- On the imaginary axis the theta series of a discrete subgroup has real part at least `1`, the
contribution of the zero vector (and is real, by `ZLattice.thetaSeries_eq_ofReal_of_re_eq_zero`). -/
theorem one_le_re_thetaSeries {τ : ℍ} (hτ : τ.re = 0) : 1 ≤ (thetaSeries L τ).re := by
  rw [← thetaCoset_zero, thetaCoset_eq_ofReal_of_re_eq_zero L 0 hτ, ofReal_re]
  simpa using (summable_exp_neg_mul_norm_add_sq L (c := π * τ.im) (by positivity) 0).le_tsum 0
    fun _ _ => (Real.exp_pos _).le

/-- The theta series of a discrete subgroup does not vanish on the imaginary axis. -/
theorem thetaSeries_ne_zero_of_re_eq_zero {τ : ℍ} (hτ : τ.re = 0) : thetaSeries L τ ≠ 0 :=
  fun h => (one_le_re_thetaSeries L hτ).not_gt (by rw [h, zero_re]; exact one_pos)

/-- The theta series of a discrete subgroup is not the zero function: its real part on the
imaginary axis is at least `1`. -/
@[simp]
theorem thetaSeries_ne_zero : thetaSeries L ≠ 0 := fun h =>
  thetaSeries_ne_zero_of_re_eq_zero L UpperHalfPlane.I_re <|
    (congrFun h UpperHalfPlane.I).trans (Pi.zero_apply _)

/-- Any bundled function on `ℍ` whose underlying function is `Θ_L` is nonzero. -/
theorem ne_zero_of_coe_eq_thetaSeries {F : Type*} [FunLike F ℍ ℂ] [Zero F] [IsZeroApply F ℍ ℂ]
    {f : F} (hf : ⇑f = thetaSeries L) : f ≠ 0 := fun h =>
  thetaSeries_ne_zero L <| hf.symm.trans <| (congrArg DFunLike.coe h).trans FunLike.coe_zero

section Sublattice

variable {M : Submodule ℤ E} {L}

end Sublattice

end ImaginaryAxis

section SublatticeFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M L : Submodule ℤ E} [DiscreteTopology L]

end SublatticeFunction

end ZLattice
