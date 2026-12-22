/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.GroupTheory.Index
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.Zeta
public import TauCeti.RingTheory.IntegralOrder.LeftOrder
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Field.Basic
import TauCeti.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import Backport.Patch.Mathlib.NumberTheory.LSeries.Dirichlet
public import Backport.Patch.Mathlib.NumberTheory.ModularForms.QExpansion
public import Backport.Patch.Mathlib.RingTheory.Int.Basic
public import Backport.Patch.Mathlib.RingTheory.Valuation.Basic


/-!
A point `z` of the upper half-plane determines the period pair `(z, 1)`
(`UpperHalfPlane.periodPair`), whose lattice is `ℤ z + ℤ`. This file records the Weierstrass
function `℘(x; ℤ z + ℤ)` of Mathlib's `PeriodPair.weierstrassP` in the coordinates of modular
forms:

* as a series over integer pairs `y`,
  `℘(x; ℤ z + ℤ) = ∑_y ((x - (y₀ z + y₁))⁻² - (y₀ z + y₁)⁻²)`;
* under `γ ∈ SL(2, ℤ)` the lattice of `γ z` is `(c z + d)⁻¹ (ℤ z + ℤ)`, so
  `℘(x / (c z + d); ℤ γz + ℤ) = (c z + d)² ℘(x; ℤ z + ℤ)`;
* summing first along the rows `y₀ = m`,
  `℘(x; ℤ z + ℤ) = ∑_m (P(x - m z) - P(m z))` with `P(w) = ∑_n (w + n)⁻²`
  (`TauCeti.UpperHalfPlane.rowSum`), and `P(w)` decays like `e^(-2π |Im w|)` as `|Im w| → ∞`
  (`TauCeti.UpperHalfPlane.norm_rowSum_le`,
  `TauCeti.UpperHalfPlane.norm_rowSum_le_of_le_abs_im`);
* in exponential form, `P(w) = (2π i)² e / (1 - e)²` and
  `∑_n (w + n)⁻³ = -(2π i)³ e (1 + e) / (2 (1 - e)³)` with `e = e^(2π i w)`, for every `w ∉ ℤ`;
  similarly `℘'(x; ℤ z + ℤ) = ∑_m -2 ∑_n (x - m z + n)⁻³`. Summed along the rows, these
  exponential forms are the series of the Tate coordinates.

These are the inputs that make the values of `℘` at the `N`-division points of `ℤ z + ℤ` weight-two
modular forms of level `Γ(N)`.

For the Weierstrass `ζ` function `PeriodPair.weierstrassZeta` and its quasi-periods
`PeriodPair.quasiPeriod`, the same rescaling of the lattice gives the weight-one transformation
laws `ζ(x / (c z + d); ℤ γz + ℤ) = (c z + d) ζ(x; ℤ z + ℤ)` and
`η(l / (c z + d); ℤ γz + ℤ) = (c z + d) η(l; ℤ z + ℤ)`, the inputs for weight one. The lattice
series of `ζ` at a division point `(b₀ z + b₁) / M` converges locally uniformly in `z`, so these
division values are holomorphic on `ℍ`. Summed along the rows `y₀ = m`, the lattice series of `ζ`
becomes a series of cotangents,
`ζ(x; ℤ z + ℤ) = ∑_m (π cot (π (x - m z)) + π cot (π m z) + x P(m z))` for `x ∉ ℤ z + ℤ`.

Finally, `ℂˣ` acts on period pairs by rescaling, `c • (ω₁, ω₂) = (c ω₁, c ω₂)`, with lattice `c Λ`;
this multiplies the lattice sums `G n` by `c⁻ⁿ`, `℘(c z)` by `c⁻²`, `℘'(c z)` by `c⁻³` and
`ζ(c z)` by `c⁻¹`, and
every lattice is a rescaling of `ℤ τ + ℤ` for some `τ` in the upper half-plane. For `c Λ ⊆ Λ'`
the index `[Λ' : c Λ]` is the absolute value of the determinant of `c` in the two lattice bases,
so it is finite.

* `UpperHalfPlane.periodPair`: the period pair `(z, 1)`.
* `TauCeti.UpperHalfPlane.rowSum`: a row `∑_n (w + n)⁻²` of the lattice series.
* `PeriodPair.instMulActionUnitsComplex`: the rescaling action `c • (ω₁, ω₂) = (c ω₁, c ω₂)`.
* `PeriodPair.latticeSMulEquiv`: multiplication by `c` from the lattice of `L` to that of `c • L`.
* `PeriodPair.Homothetic`: homothety `∃ c : ℂˣ, L'.lattice = (c • L).lattice` between period pairs.
* `TauCeti.PeriodPairHomothetyClass`: the quotient of `PeriodPair` by homothety, with universal map
  `TauCeti.PeriodPairHomothetyClass.lift` and multiplier order
  `TauCeti.PeriodPairHomothetyClass.leftOrder`.

* `UpperHalfPlane.hasSum_weierstrassP_periodPair`,
  `UpperHalfPlane.hasSum_derivWeierstrassP_periodPair`: the series of `℘` and `℘'` over integer
  pairs.
* `UpperHalfPlane.intCast_mul_smul_add_intCast`: the lattice points of `γ z` in terms of those
  of `z`.
* `UpperHalfPlane.weierstrassP_periodPair_smul`: the modular transformation law.
* `UpperHalfPlane.div_denom_mem_lattice_periodPair_smul_iff`: the lattice of `γ z` is
  `(c z + d)⁻¹` times that of `z`.
* `UpperHalfPlane.hasSum_weierstrassZeta_periodPair`: the series of `ζ` over integer pairs.
* `UpperHalfPlane.weierstrassZeta_periodPair_smul`,
  `UpperHalfPlane.quasiPeriod_periodPair_smul`: the modular transformation laws of `ζ` and of its
  quasi-periods.
* `UpperHalfPlane.hasSum_weierstrassP_periodPair_rows`,
  `UpperHalfPlane.hasSum_derivWeierstrassP_periodPair_rows`,
  `UpperHalfPlane.hasSum_weierstrassZeta_periodPair_rows`: the sums along rows.
* `TauCeti.UpperHalfPlane.rowSum_eq_cexp`,
  `TauCeti.UpperHalfPlane.tsum_one_div_add_intCast_pow_three_eq_cexp`: the rows `∑_n (w + n)⁻²`
  and `∑_n (w + n)⁻³` as rational functions of `e^(2π i w)`, for every `w ∉ ℤ`.
* `TauCeti.UpperHalfPlane.norm_rowSum_le`, `TauCeti.UpperHalfPlane.norm_rowSum_le_of_le_abs_im`:
  the exponential decay of the rows.
* `TauCeti.UpperHalfPlane.tendsto_pi_mul_cot_pi_mul_add_pi_mul_I_atImInfty`,
  `TauCeti.UpperHalfPlane.tendsto_pi_mul_cot_pi_mul_sub_pi_mul_I_atImInfty`: cotangents of points
  whose imaginary part grows linearly in `Im z` tend to `∓ π i` at `i∞`.
* `TauCeti.UpperHalfPlane.tendsto_rowSum_atImInfty`: rows whose imaginary part grows linearly in
  `Im z` vanish at `i∞`.
* `TauCeti.UpperHalfPlane.rowSum_zero`: the row at `0` is `2 ζ(2)`.
* `TauCeti.UpperHalfPlane.tendstoLocallyUniformly_weierstrassZeta_periodPair_div`,
  `TauCeti.UpperHalfPlane.mdifferentiable_weierstrassZeta_periodPair_div`: the division values
  `z ↦ ζ((b₀ z + b₁) / M; ℤ z + ℤ)` are locally uniform limits of their partial sums, hence
  holomorphic on `ℍ`.
* `PeriodPair.lattice_smul`: the lattice of `c • L` is `c Λ`.
* `PeriodPair.relIndex_lattice_smul_eq_natAbs`, `PeriodPair.relIndex_lattice_smul_ne_zero`: for
  `c Λ ⊆ Λ'`, the index `[Λ' : c Λ]` is the absolute value of the determinant of the integer
  matrix of `c` in the two lattice bases, and is finite.
* `PeriodPair.relIndex_div_mul_mem_lattice`: with `n = [Λ' : c Λ]`, `(n / c) Λ' ⊆ Λ`.
* `PeriodPair.G_smul`, `PeriodPair.g₂_smul`, `PeriodPair.g₃_smul`,
  `PeriodPair.weierstrassP_smul`, `PeriodPair.derivWeierstrassP_smul`,
  `PeriodPair.deriv_derivWeierstrassP_smul`: rescaling the lattice by `c` rescales `G n` by `c⁻ⁿ`,
  `℘` by `c⁻²`, `℘'` by `c⁻³` and `℘''` by `c⁻⁴`.
* `PeriodPair.weierstrassZeta_smul`, `PeriodPair.quasiPeriod_smul`: rescaling the lattice by `c`
  rescales `ζ` and the quasi-periods by `c⁻¹`.
* `PeriodPair.G_eq_of_lattice_eq`, `PeriodPair.weierstrassP_eq_of_lattice_eq`,
  `PeriodPair.derivWeierstrassP_eq_of_lattice_eq`: the lattice sums, `℘` and `℘'` depend only on
  the lattice.
* `UpperHalfPlane.lattice_periodPair_smul`: the lattice of `γ z` is `(c z + d)⁻¹ (ℤ z + ℤ)`, as a
  rescaled period pair.
* `UpperHalfPlane.intCast_mul_add_intCast_eq_zero_iff`: `z` and `1` are linearly independent
  over `ℤ`.
* `UpperHalfPlane.mem_zpowers_iff_mem_lattice_periodPair`: for `q = e^(2π i z)`, the map
  `x ↦ e^(2π i x)` carries exactly the lattice `ℤ z + ℤ` into `q^ℤ`.
* `UpperHalfPlane.latticeQuotientEquivZPowers`: for `q = e^(2π i z)`, the map `x ↦ e^(2π i x)`
  induces `ℂ / (ℤ z + ℤ) ≃ ℂˣ / q^ℤ`.
* `PeriodPair.exists_lattice_eq_smul_periodPair`: every lattice is homothetic to `ℤ τ + ℤ`.
* `UpperHalfPlane.homothetic_periodPair_iff`: `ℤ τ + ℤ` and `ℤ τ' + ℤ` are homothetic iff `τ'` lies
  in the `SL(2, ℤ)`-orbit of `τ`.
* `PeriodPair.leftOrder_lattice_smul`, `PeriodPair.Homothetic.leftOrder_lattice_eq`,
  `UpperHalfPlane.leftOrder_lattice_periodPair_smul`,
  `UpperHalfPlane.mem_leftOrder_lattice_periodPair_iff`: rescaling, homothety, and `SL(2, ℤ)`
  invariance and generator characterization of the complex scalar multiplier order `leftOrder`.
* `PeriodPair.intCast_mul_sub_mul_eq_normSq`,
  `PeriodPair.exists_sq_sub_intCast_mul_add_intCast_eq_zero`: the integer matrix of a
  multiplier `α` has determinant `|α|²`, and `α² - (2 Re α) α + |α|² = 0` with
  integer trace and norm.
* `PeriodPair.isIntegral_of_mem_leftOrder_lattice`: every multiplier is an algebraic integer.
* `PeriodPair.exists_intCast_eq_of_mem_leftOrder_lattice_of_im_eq_zero`,
  `PeriodPair.leftOrder_lattice_eq_bot_iff`: the real multipliers are the integers, and the
  multiplier order is `ℤ` exactly when all multipliers are real.
* `PeriodPair.lattice_smul_eq_self_of_pow_eq_one`: if a primitive `n`-th root of unity preserves a
  lattice, so does every `n`-th root of unity.
* `UpperHalfPlane.lattice_I_smul_periodPair_I`, `UpperHalfPlane.lattice_ρ_smul_periodPair_ρ`: the
  lattices `ℤ i + ℤ` and `ℤ ρ + ℤ` are preserved by multiplication by `i` and by `ρ`.
-/

public section

noncomputable section

open Complex PeriodPair Matrix UpperHalfPlane
open scoped MatrixGroups Real

namespace UpperHalfPlane

/-- The period pair `(z, 1)` of a point `z` of the upper half-plane; its lattice is `ℤ z + ℤ`. -/
def periodPair (z : ℍ) : PeriodPair where
  ω₁ := z
  ω₂ := 1
  indep := by
    refine LinearIndependent.pair_iff.mpr fun s t h ↦ ?_
    have hs : s = 0 := by
      have him := congrArg Complex.im h
      simp only [Complex.real_smul, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, mul_one, Complex.zero_im] at him
      exact (mul_eq_zero.mp him).resolve_right z.im_pos.ne'
    subst hs
    simpa using h

@[simp]
lemma periodPair_ω₁ (z : ℍ) : z.periodPair.ω₁ = z := (rfl)

@[simp]
lemma periodPair_ω₂ (z : ℍ) : z.periodPair.ω₂ = 1 := (rfl)

/-- The points `m z + n` with `m n : ℤ` lie in the lattice of `z.periodPair`. -/
lemma intCast_mul_add_intCast_mem_lattice_periodPair (z : ℍ) (m n : ℤ) :
    (m : ℂ) * z + n ∈ z.periodPair.lattice :=
  mem_lattice.mpr ⟨m, n, by simp⟩

/-- A point `x ∉ ℤ z + ℤ` stays off the integers after subtracting an integer multiple of `z`. -/
lemma sub_intCast_mul_mem_integerComplement (z : ℍ) {x : ℂ}
    (hx : x ∉ z.periodPair.lattice) (m : ℤ) : x - m * z ∈ integerComplement := by
  rintro ⟨n, hn⟩
  refine hx ?_
  rw [show x = m * z + n by rw [hn]; ring]
  exact intCast_mul_add_intCast_mem_lattice_periodPair z m n

/-- The integer pairs parametrize the lattice of `z.periodPair` by `y ↦ y₀ z + y₁`. -/
private def latticeEquiv (z : ℍ) : (Fin 2 → ℤ) ≃ z.periodPair.lattice :=
  (finTwoArrowEquiv ℤ).trans z.periodPair.latticeEquivProd.symm.toEquiv

private lemma coe_latticeEquiv (z : ℍ) (y : Fin 2 → ℤ) :
    (latticeEquiv z y : ℂ) = y 0 * z + y 1 := by
  simp [latticeEquiv, latticeEquiv_symm_apply]

/-- **The Weierstrass function of `ℤ z + ℤ` as a series over integer pairs**:
`℘(x; ℤ z + ℤ) = ∑_y ((x - (y₀ z + y₁))⁻² - (y₀ z + y₁)⁻²)`, the series converging absolutely. -/
theorem hasSum_weierstrassP_periodPair (z : ℍ) (x : ℂ) :
    HasSum (fun y : Fin 2 → ℤ ↦ 1 / (x - (y 0 * z + y 1)) ^ 2 - 1 / ((y 0 : ℂ) * z + y 1) ^ 2)
      (℘[z.periodPair] x) := by
  have h := z.periodPair.hasSum_weierstrassP x
  rw [← (latticeEquiv z).hasSum_iff] at h
  simpa only [Function.comp_def, coe_latticeEquiv] using h

/-- In the coordinates of `γ z`, the lattice point `y₀ γz + y₁` is `(y γ)₀ z + (y γ)₁` divided by
`c z + d`. -/
lemma intCast_mul_smul_add_intCast (γ : SL(2, ℤ)) (z : ℍ) (y : Fin 2 → ℤ) :
    (y 0 : ℂ) * ↑(γ • z) + y 1 =
      (((y ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) 0 : ℂ) * z +
        (y ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ)) 1) / denom γ z := by
  simpa [EisensteinSeries.eisSummand, div_eq_inv_mul] using
    EisensteinSeries.eisSummand_SL2_apply (-1) y γ z

/-- **The modular transformation of `℘`.** For `γ ∈ SL(2, ℤ)` the lattice of `γ z` is
`(c z + d)⁻¹ (ℤ z + ℤ)`, so `℘(x / (c z + d); ℤ γz + ℤ) = (c z + d)² ℘(x; ℤ z + ℤ)`. -/
theorem weierstrassP_periodPair_smul (γ : SL(2, ℤ)) (z : ℍ) (x : ℂ) :
    ℘[(γ • z).periodPair] (x / denom γ z) = denom γ z ^ 2 * ℘[z.periodPair] x := by
  have _ := denom_ne_zero γ z
  -- reindex the integer pairs by `y ↦ y γ`
  let e : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) :=
    Matrix.toLinearEquivRight'OfInv
      (M := ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ))
      (M' := (γ : Matrix (Fin 2) (Fin 2) ℤ))
      (by simp [Matrix.adjugate_mul]) (by simp [Matrix.mul_adjugate])
  have h := (hasSum_weierstrassP_periodPair z x).mul_left (denom γ z ^ 2)
  rw [← e.toEquiv.hasSum_iff] at h
  refine (hasSum_weierstrassP_periodPair (γ • z) (x / denom γ z)).unique (h.congr_fun fun y ↦ ?_)
  simp only [Function.comp_apply, LinearEquiv.coe_toEquiv, e,
    Matrix.toLinearEquivRight'OfInv_apply, Matrix.toLinearMapRight'_apply,
    intCast_mul_smul_add_intCast γ z y]
  rw [← sub_div, div_pow, div_pow, one_div_div, one_div_div]
  ring

/-- The lattice of `γ z` is `(c z + d)⁻¹` times that of `z`. -/
lemma div_denom_mem_lattice_periodPair_smul_iff (γ : SL(2, ℤ)) (z : ℍ) (x : ℂ) :
    x / denom γ z ∈ (γ • z).periodPair.lattice ↔ x ∈ z.periodPair.lattice := by
  have hD := denom_ne_zero γ z
  constructor
  · intro h
    obtain ⟨m, n, hmn⟩ := mem_lattice.mp h
    have h' := intCast_mul_smul_add_intCast γ z ![m, n]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, periodPair_ω₁, periodPair_ω₂,
      mul_one] at h' hmn
    rw [hmn, div_left_inj' hD] at h'
    rw [h']
    exact intCast_mul_add_intCast_mem_lattice_periodPair z _ _
  · intro h
    obtain ⟨m, n, rfl⟩ := mem_lattice.mp h
    -- the integer pair `y = (m, n) γ⁻¹` has `y γ = (m, n)`
    set y : Fin 2 → ℤ := ![m, n] ᵥ* ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)
    have hy : y ᵥ* (γ : Matrix (Fin 2) (Fin 2) ℤ) = ![m, n] := by
      rw [Matrix.vecMul_vecMul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, Matrix.vecMul_one]
    have h' := intCast_mul_smul_add_intCast γ z y
    rw [hy] at h'
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, periodPair_ω₁, periodPair_ω₂,
      mul_one] at h' ⊢
    rw [← h']
    exact intCast_mul_add_intCast_mem_lattice_periodPair (γ • z) _ _

/-- **The Weierstrass `ζ` function of `ℤ z + ℤ` as a series over integer pairs**:
`ζ(x; ℤ z + ℤ) = ∑_y (1 / (x - (y₀ z + y₁)) + 1 / (y₀ z + y₁) + x / (y₀ z + y₁)²)`, the series
converging absolutely. -/
theorem hasSum_weierstrassZeta_periodPair (z : ℍ) (x : ℂ) :
    HasSum (fun y : Fin 2 → ℤ ↦ 1 / (x - (y 0 * z + y 1)) + 1 / ((y 0 : ℂ) * z + y 1) +
      x / ((y 0 : ℂ) * z + y 1) ^ 2) (z.periodPair.weierstrassZeta x) := by
  have h := z.periodPair.hasSum_weierstrassZeta x
  rw [← (latticeEquiv z).hasSum_iff] at h
  simpa only [Function.comp_def, coe_latticeEquiv] using h

/-- **The modular transformation of `ζ`.** For `γ ∈ SL(2, ℤ)` the lattice of `γ z` is
`(c z + d)⁻¹ (ℤ z + ℤ)`, so `ζ(x / (c z + d); ℤ γz + ℤ) = (c z + d) ζ(x; ℤ z + ℤ)`. -/
theorem weierstrassZeta_periodPair_smul (γ : SL(2, ℤ)) (z : ℍ) (x : ℂ) :
    (γ • z).periodPair.weierstrassZeta (x / denom γ z) =
      denom γ z * z.periodPair.weierstrassZeta x := by
  have hD := denom_ne_zero γ z
  -- reindex the integer pairs by `y ↦ y γ`
  let e : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) :=
    Matrix.toLinearEquivRight'OfInv
      (M := ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ))
      (M' := (γ : Matrix (Fin 2) (Fin 2) ℤ))
      (by simp [Matrix.adjugate_mul]) (by simp [Matrix.mul_adjugate])
  have h := (hasSum_weierstrassZeta_periodPair z x).mul_left (denom γ z)
  rw [← e.toEquiv.hasSum_iff] at h
  refine (hasSum_weierstrassZeta_periodPair (γ • z) (x / denom γ z)).unique
    (h.congr_fun fun y ↦ ?_)
  simp only [Function.comp_apply, LinearEquiv.coe_toEquiv, e,
    Matrix.toLinearEquivRight'OfInv_apply, Matrix.toLinearMapRight'_apply,
    intCast_mul_smul_add_intCast γ z y]
  rw [← sub_div, one_div_div, one_div_div, div_pow, div_div_div_eq, pow_two (denom γ z),
    ← mul_assoc, mul_comm (denom γ z) (_ ^ 2), mul_div_mul_right _ _ hD]
  ring

/-- **The modular transformation of the quasi-periods.** The quasi-period of the lattice
point `l / (c z + d)` of `ℤ γz + ℤ` is `(c z + d)` times that of `l` in `ℤ z + ℤ`. -/
theorem quasiPeriod_periodPair_smul (γ : SL(2, ℤ)) (z : ℍ) (l : z.periodPair.lattice) :
    (γ • z).periodPair.quasiPeriod
        ⟨l / denom γ z, (div_denom_mem_lattice_periodPair_smul_iff γ z l).mpr l.property⟩ =
      denom γ z * z.periodPair.quasiPeriod l := by
  rw [← weierstrassZeta_coe, ← weierstrassZeta_coe, weierstrassZeta_periodPair_smul]

end UpperHalfPlane

namespace TauCeti.UpperHalfPlane

/-- A row `P(w) = ∑_n (w + n)⁻²` of the lattice series of `ℤ z + ℤ`: the row `y₀ = m` of
`℘(x; ℤ z + ℤ)` is `P(x - m z) - P(m z)`. -/
def rowSum (w : ℂ) : ℂ := ∑' n : ℤ, 1 / (w + n) ^ 2

lemma rowSum_def (w : ℂ) : rowSum w = ∑' n : ℤ, 1 / (w + n) ^ 2 := (rfl)

/-- The rows `∑_n (w + n)⁻²` of the lattice series are absolutely convergent. -/
lemma summable_one_div_add_intCast_sq (w : ℂ) :
    Summable fun n : ℤ ↦ 1 / (w + n) ^ 2 := by
  simpa [one_div] using EisensteinSeries.linear_right_summable w 1 (k := 2) le_rfl

/-- The row `∑_n (w + n)⁻²` converges to `rowSum w`. -/
lemma hasSum_rowSum (w : ℂ) : HasSum (fun n : ℤ ↦ 1 / (w + n) ^ 2) (rowSum w) := by
  rw [rowSum_def]
  exact (summable_one_div_add_intCast_sq w).hasSum

/-- The rows are even functions. -/
lemma rowSum_neg (w : ℂ) : rowSum (-w) = rowSum w := by
  rw [rowSum_def, rowSum_def, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  simp only [Equiv.neg_apply, Int.cast_neg]
  ring

/-- **The rows decay exponentially**: for `w` in the upper half-plane and `q = e^(2π i w)`,
`‖∑_n (w + n)⁻²‖ ≤ 4 π² ‖q‖ / (1 - ‖q‖)²`. -/
theorem norm_rowSum_le (w : ℍ) :
    ‖rowSum w‖ ≤
      4 * π ^ 2 * ‖cexp (2 * π * Complex.I * w)‖ /
        (1 - ‖cexp (2 * π * Complex.I * w)‖) ^ 2 := by
  have H := EisensteinSeries.qExpansion_identity (k := 1) le_rfl w
  simp only [Nat.reduceAdd, pow_one, Nat.factorial_one, Nat.cast_one, div_one] at H
  set q := cexp (2 * π * Complex.I * w)
  have hq : ‖q‖ < 1 := norm_exp_two_pi_I_lt_one w
  have h1 : 1 - ‖q‖ ≤ ‖1 - q‖ := by
    simpa using norm_sub_norm_le (1 : ℂ) q
  have h2 : ‖(-2 * π * Complex.I : ℂ)‖ ^ 2 = 4 * π ^ 2 := by
    simp [abs_of_pos Real.pi_pos]
    ring
  rw [rowSum_def, H, tsum_coe_mul_geometric_of_norm_lt_one hq, norm_mul, norm_div, norm_pow,
    norm_pow, h2, mul_div_assoc]
  gcongr

/-- **The rows decay exponentially away from the real axis**: if `0 < t ≤ |Im w|`, then
`‖∑_n (w + n)⁻²‖ ≤ 4 π² e^(-2π |Im w|) / (1 - e^(-2π t))²`. -/
theorem norm_rowSum_le_of_le_abs_im {w : ℂ} {t : ℝ} (ht : 0 < t) (hw : t ≤ |w.im|) :
    ‖rowSum w‖ ≤ 4 * π ^ 2 / (1 - Real.exp (-2 * π * t)) ^ 2 * Real.exp (-2 * π * |w.im|) := by
  have hθ : Real.exp (-2 * π * t) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  -- reduce to `0 < Im w` by evenness
  wlog hpos : 0 < w.im generalizing w
  · have hne : w.im ≠ 0 := by
      intro h
      rw [h, abs_zero] at hw
      linarith
    have := this (w := -w) (by simpa using hw)
      (by simpa using lt_of_le_of_ne (not_lt.mp hpos) hne)
    rwa [rowSum_neg, Complex.neg_im, abs_neg] at this
  rw [abs_of_pos hpos] at hw ⊢
  have hq : ‖cexp (2 * π * Complex.I * w)‖ = Real.exp (-2 * π * w.im) := by
    rw [Complex.norm_exp]
    congr 1
    simp
  have h := norm_rowSum_le (UpperHalfPlane.mk w hpos)
  simp only [hq] at h
  have hle : Real.exp (-2 * π * w.im) ≤ Real.exp (-2 * π * t) := by
    rw [Real.exp_le_exp]
    nlinarith [Real.pi_pos]
  refine h.trans ?_
  rw [div_mul_eq_mul_div, mul_div_assoc, mul_div_assoc]
  gcongr

open Filter Topology in
/-- **The cotangent tends to `-i` at `i∞`**: if the imaginary part of `w(z)` grows at least like
`c Im z` for some `c > 0`, then `π cot (π w(z)) → -π i` as `Im z → ∞`. -/
theorem tendsto_pi_mul_cot_pi_mul_add_pi_mul_I_atImInfty {w : ℍ → ℂ} {c : ℝ} (hc : 0 < c)
    (hw : ∀ z, c * z.im ≤ (w z).im) :
    Tendsto (fun z ↦ π * cot (π * w z) + π * Complex.I) atImInfty (𝓝 0) := by
  have him : Tendsto (fun z : ℍ ↦ z.im) atImInfty atTop := tendsto_comap
  set K : ℝ := 2 * π / (1 - Real.exp (-2 * π * c))
  have hK : 0 ≤ K := div_nonneg (by positivity)
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])))
  have hexp : Tendsto (fun z : ℍ ↦ K * Real.exp (-(2 * π * c * z.im))) atImInfty (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (him.const_mul_atTop (by positivity : 0 < 2 * π * c))).const_mul K
  refine squeeze_zero_norm' ?_ hexp
  filter_upwards [him.eventually_ge_atTop 1] with z hz
  refine (norm_pi_mul_cot_pi_mul_add_pi_mul_I_le hc (by nlinarith [hw z])).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK)
  nlinarith [hw z, Real.pi_pos]

open Filter Topology in
/-- **The cotangent tends to `i` at `i∞` in the lower half-plane**: if the imaginary part of
`w(z)` decreases at least like `-c Im z` for some `c > 0`, then `π cot (π w(z)) → π i` as
`Im z → ∞`. -/
theorem tendsto_pi_mul_cot_pi_mul_sub_pi_mul_I_atImInfty {w : ℍ → ℂ} {c : ℝ} (hc : 0 < c)
    (hw : ∀ z, c * z.im ≤ -(w z).im) :
    Tendsto (fun z ↦ π * cot (π * w z) - π * Complex.I) atImInfty (𝓝 0) := by
  have h := (tendsto_pi_mul_cot_pi_mul_add_pi_mul_I_atImInfty (w := fun z ↦ -w z) hc
    (by simpa using hw)).neg
  rw [neg_zero] at h
  refine h.congr fun z ↦ ?_
  simp only [mul_neg, cot_neg]
  ring

end TauCeti.UpperHalfPlane

namespace UpperHalfPlane

open TauCeti.UpperHalfPlane

/-- **The Weierstrass function of `ℤ z + ℤ` summed along rows**:
`℘(x; ℤ z + ℤ) = ∑_m (∑_n (x - m z + n)⁻² - ∑_n (m z + n)⁻²)`. -/
theorem hasSum_weierstrassP_periodPair_rows (z : ℍ) (x : ℂ) :
    HasSum (fun m : ℤ ↦ rowSum (x - m * z) - rowSum (m * z)) (℘[z.periodPair] x) := by
  have h := hasSum_weierstrassP_periodPair z x
  rw [← (finTwoArrowEquiv ℤ).symm.hasSum_iff] at h
  refine h.prod_fiberwise fun m ↦ ?_
  have h₁ : HasSum (fun n : ℤ ↦ 1 / (x - (m * z + n)) ^ 2) (rowSum (x - m * z)) := by
    rw [← rowSum_neg]
    convert hasSum_rowSum (-(x - m * z)) using 2 with n
    ring
  simpa [Function.comp_def] using h₁.sub (hasSum_rowSum ((m : ℂ) * z))

/-- **The Weierstrass `ζ` function of `ℤ z + ℤ` summed along rows**: for `x ∉ ℤ z + ℤ`,
`ζ(x; ℤ z + ℤ) = ∑_m (π cot (π (x - m z)) + π cot (π m z) + x ∑_n (m z + n)⁻²)`. Each row of the
lattice series is summed by the expansion of the cotangent over `ℤ`; the row `m = 0` is
`π cot (π x) + x ∑_{n ≠ 0} n⁻²`, as `cot 0 = 0`. -/
theorem hasSum_weierstrassZeta_periodPair_rows (z : ℍ) {x : ℂ} (hx : x ∉ z.periodPair.lattice) :
    HasSum (fun m : ℤ ↦ π * cot (π * (x - m * z)) + π * cot (π * (m * z)) + x * rowSum (m * z))
      (z.periodPair.weierstrassZeta x) := by
  have h := hasSum_weierstrassZeta_periodPair z x
  rw [← (finTwoArrowEquiv ℤ).symm.hasSum_iff] at h
  refine h.prod_fiberwise fun m ↦ ?_
  have h₁ : HasSum (fun n : ℤ ↦ 1 / (x - m * z - n) + 1 / (n : ℂ))
      (π * cot (π * (x - m * z))) := by
    exact TauCeti.hasSum_one_div_sub_intCast_add_one_div_intCast
      (sub_intCast_mul_mem_integerComplement z hx m)
  have h₂ : HasSum (fun n : ℤ ↦ 1 / (-((m : ℂ) * z) - n) + 1 / (n : ℂ))
      (π * cot (π * -((m : ℂ) * z))) := by
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    refine TauCeti.hasSum_one_div_sub_intCast_add_one_div_intCast fun ⟨n, hn⟩ ↦ hm ?_
    have him := congrArg Complex.im hn
    simp only [Complex.intCast_im, Complex.neg_im, Complex.mul_im, Complex.intCast_re,
      UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, zero_mul, add_zero] at him
    exact_mod_cast (mul_eq_zero.mp (neg_eq_zero.mp him.symm)).resolve_right z.im_ne_zero
  convert (h₁.sub h₂).add ((hasSum_rowSum ((m : ℂ) * z)).mul_left x) using 1
  · ext n
    have hneg : -((m : ℂ) * z) - n = -(m * z + n) := by ring
    simp only [Function.comp_apply, finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, hneg, one_div_neg_eq_neg_one_div]
    ring
  · rw [mul_neg, cot_neg]
    ring

end UpperHalfPlane

namespace TauCeti.UpperHalfPlane

open EisensteinSeries Filter
open scoped Topology Manifold

/-- Subtracting the lattice point `y₀ z + y₁` from the division point `(b₀ z + b₁) / N` and
scaling by `N` gives the point of the integer pair `b - N y`. -/
lemma intCast_sub_nsmul_mul_add_intCast {N : ℕ} [NeZero N] (b y : Fin 2 → ℤ) (z : ℂ) :
    ((b - N • y) 0 : ℂ) * z + (b - N • y) 1 =
      N * (((b 0 : ℂ) * z + b 1) / N - (y 0 * z + y 1)) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp only [Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, Int.cast_sub,
    Int.cast_mul, Int.cast_natCast]
  field_simp
  ring

/-- The lattice series of `ζ` at the division point `(b₀ z + b₁) / M` converges locally uniformly
in `z`. -/
theorem tendstoLocallyUniformly_weierstrassZeta_periodPair_div (M : ℕ) (b : Fin 2 → ℤ) :
    TendstoLocallyUniformly
      (fun (s : Finset (Fin 2 → ℤ)) (z : ℍ) ↦ ∑ y ∈ s,
        (1 / (((b 0 : ℂ) * z + b 1) / M - (y 0 * z + y 1)) + 1 / ((y 0 : ℂ) * z + y 1) +
          ((b 0 : ℂ) * z + b 1) / M / ((y 0 : ℂ) * z + y 1) ^ 2))
      (fun z : ℍ ↦ z.periodPair.weierstrassZeta (((b 0 : ℂ) * z + b 1) / M)) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨A, B, hB, HABK⟩ := subset_verticalStrip_of_isCompact hK
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := fun z : ℍ ↦ (z : ℂ))
    continuous_coe.continuousOn
  set r₀ := r ⟨⟨A, B⟩, hB⟩
  have hr₀ : 0 < r₀ := r_pos _
  set R : ℝ := ‖(b 0 : ℂ)‖ * |C| + ‖(b 1 : ℂ)‖ + 1
  have hR : 0 < R := by positivity
  have hlim : (fun z : ℍ ↦ z.periodPair.weierstrassZeta (((b 0 : ℂ) * z + b 1) / M)) =
      fun z : ℍ ↦ ∑' y : Fin 2 → ℤ, (1 / (((b 0 : ℂ) * z + b 1) / M - (y 0 * z + y 1)) +
        1 / ((y 0 : ℂ) * z + y 1) + ((b 0 : ℂ) * z + b 1) / M / ((y 0 : ℂ) * z + y 1) ^ 2) :=
    funext fun z ↦ (hasSum_weierstrassZeta_periodPair z _).tsum_eq.symm
  rw [hlim]
  refine tendstoUniformlyOn_tsum_of_cofinite_eventually
    (u := fun y ↦ 2 * R ^ 2 * r₀ ^ (-3 : ℝ) * ‖y‖ ^ (-3 : ℝ))
    ((summable_one_div_norm_rpow (by norm_num)).mul_left _) ?_
  have hev : ∀ᶠ y : Fin 2 → ℤ in cofinite, 2 * R / r₀ ≤ ‖y‖ := by
    rw [← cocompact_eq_cofinite]
    exact tendsto_norm_cocompact_atTop.eventually_ge_atTop _
  filter_upwards [hev] with y hy z hz
  have hy' : 2 * R ≤ r₀ * ‖y‖ := by
    rwa [div_le_iff₀' hr₀] at hy
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp only [norm_zero, mul_zero] at hy'
    linarith
  have hl : r₀ * ‖y‖ ≤ ‖(y 0 : ℂ) * z + y 1‖ :=
    (mul_le_mul_of_nonneg_right (r_lower_bound_on_verticalStrip z hB (HABK hz))
      (norm_nonneg _)).trans (r_mul_max_le z hy0)
  have hx : ‖((b 0 : ℂ) * z + b 1) / M‖ < R :=
    (Complex.norm_mul_add_div_natCast_le M _ _ ((hC z hz).trans (le_abs_self C))).trans_lt
      (lt_add_one _)
  refine (weierstrassZeta_bound hx (hy'.trans hl)).trans ?_
  rw [mul_assoc (2 * R ^ 2), ← Real.mul_rpow hr₀.le (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by positivity) hl (by norm_num)) (by positivity)

/-- The partial sums of the lattice series of `ζ` at a division point are holomorphic: in
Eisenstein summands, the terms are `M (b - M y)⁻¹ + y⁻¹ + x y⁻²` with `x = (b₀ z + b₁) / M`. -/
private lemma mdifferentiable_weierstrassZeta_periodPair_div_term (M : ℕ) [NeZero M]
    (b y : Fin 2 → ℤ) :
    MDiff fun z : ℍ ↦ (1 / (((b 0 : ℂ) * z + b 1) / M - (y 0 * z + y 1)) +
      1 / ((y 0 : ℂ) * z + y 1) + ((b 0 : ℂ) * z + b 1) / M / ((y 0 : ℂ) * z + y 1) ^ 2 : ℂ) := by
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hS (k : ℤ) (v : Fin 2 → ℤ) : MDiff (eisSummand k v) :=
    UpperHalfPlane.mdifferentiable_iff.mpr (eisSummand_extension_differentiableOn k v)
  have hx : MDiff fun z : ℍ ↦ ((b 0 : ℂ) * z + b 1) / M :=
    ((mdifferentiable_const.mul mdifferentiable_coe).add mdifferentiable_const).mul
      mdifferentiable_const
  have h : (fun z : ℍ ↦ 1 / (((b 0 : ℂ) * z + b 1) / M - (y 0 * z + y 1)) +
      1 / ((y 0 : ℂ) * z + y 1) + ((b 0 : ℂ) * z + b 1) / M / ((y 0 : ℂ) * z + y 1) ^ 2) =
      fun z ↦ M * eisSummand 1 (b - M • y) z + eisSummand 1 y z +
        ((b 0 : ℂ) * z + b 1) / M * eisSummand 2 y z := by
    ext z
    rw [eisSummand, eisSummand, eisSummand, intCast_sub_nsmul_mul_add_intCast,
      _root_.zpow_neg_one, _root_.zpow_neg_one, _root_.zpow_neg, zpow_ofNat, mul_inv,
      mul_inv_cancel_left₀ hM]
    simp only [div_eq_mul_inv, one_mul]
  rw [h]
  exact ((mdifferentiable_const.mul (hS 1 _)).add (hS 1 y)).add (hx.mul (hS 2 y))

/-- Each division value of `ζ` is holomorphic on `ℍ`. -/
theorem mdifferentiable_weierstrassZeta_periodPair_div (M : ℕ) (b : Fin 2 → ℤ) :
    MDiff fun z : ℍ ↦ z.periodPair.weierstrassZeta (((b 0 : ℂ) * z + b 1) / M) := by
  rcases eq_or_ne M 0 with rfl | hM
  · simpa [PeriodPair.weierstrassZeta_zero] using
      (mdifferentiable_const : MDiff fun _ : ℍ ↦ (0 : ℂ))
  have : NeZero M := ⟨hM⟩
  exact mdifferentiable_of_tendstoLocallyUniformly
    (tendstoLocallyUniformly_weierstrassZeta_periodPair_div M b) (Eventually.of_forall fun s ↦ by
      convert MDifferentiable.sum (t := s)
        fun y _ ↦ mdifferentiable_weierstrassZeta_periodPair_div_term M b y using 1
      ext z
      simp [Finset.sum_apply])

end TauCeti.UpperHalfPlane

/-! ### Rescaling a period pair -/

namespace PeriodPair

/-- Multiplying a period pair by a nonzero complex number: `c • (ω₁, ω₂) = (c ω₁, c ω₂)`. Its
lattice is `c Λ` (`PeriodPair.lattice_smul`). -/
instance instSMulUnitsComplex : SMul ℂˣ PeriodPair where
  smul c L :=
    { ω₁ := c * L.ω₁
      ω₂ := c * L.ω₂
      indep := by
        convert L.indep.map' (LinearMap.mulLeft ℝ (c : ℂ))
          (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ c.ne_zero)) using 1
        ext i
        fin_cases i <;> rfl }

variable (L : PeriodPair) (c : ℂˣ)

@[simp]
lemma smul_ω₁ : (c • L).ω₁ = c * L.ω₁ := rfl

@[simp]
lemma smul_ω₂ : (c • L).ω₂ = c * L.ω₂ := rfl

section RootsOfUnity

variable {L}

end RootsOfUnity

end PeriodPair

namespace UpperHalfPlane

end UpperHalfPlane

namespace PeriodPair

section Multipliers

/-! ### Multipliers are algebraic integers of degree at most two

This follows J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Graduate Texts in
Mathematics 106, Springer, 2009, §VI.5: write `α ω₁ = a ω₁ + b ω₂` and
`α ω₂ = e ω₁ + f ω₂` with integers `a, b, e, f`; then `α` is a root of the characteristic
polynomial of this integer matrix, whose determinant is `|α|²`, and a real multiplier is an
integer. -/

open ComplexConjugate

variable {L : PeriodPair}

end Multipliers

end PeriodPair

namespace UpperHalfPlane

-- Not `@[simp]`: `ModularGroup.sl_moeb` simplifies its left side, so it fails `simpNF`.

end UpperHalfPlane

namespace TauCeti

namespace PeriodPairHomothetyClass

-- Not `@[simp]`: `ModularGroup.sl_moeb` simplifies its left side, so it fails `simpNF`.

end PeriodPairHomothetyClass

end TauCeti

namespace TauCeti

open scoped Manifold

variable {EY : Type*} [NormedAddCommGroup EY] [NormedSpace ℂ EY] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℂ EY H} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y]
  {n : WithTop ℕ∞}

end TauCeti
