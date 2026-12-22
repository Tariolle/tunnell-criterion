/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.GeneralizedBernoulli
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.QExpansion
import TauCeti.NumberTheory.DirichletCharacter.LValues
import TauCeti.NumberTheory.ModularForms.Cusps.Basic


/-!
For a Dirichlet character `ψ` modulo `u` and a primitive character `φ` modulo `v`, not both
trivial, with `ψ(-1) φ(-1) = 1`, this file normalizes the weight-two Eisenstein series with
character `G₂^{ψ,φ}` (`TauCeti.EisensteinSeries.charG2MF`) so that its first Fourier coefficient
is `1`. The normalized series `E₂^{ψ,φ}` lies in `M₂(N, ψφ)` and has the full `q`-expansion

`E₂^{ψ,φ} = δ_{u = 1} · (-B₂,φ / 4) + ∑_{n ≥ 1} σ₁^{ψ,φ}(n) qⁿ`,

where `B₂,φ` is the generalized Bernoulli number and `σ₁^{ψ,φ}(n) = ∑_{d ∣ n} ψ(n/d) φ(d) d` is
the twisted divisor sum. This is the weight-two case of the formula for
`TauCeti.EisensteinSeries.normalizedCharEisensteinSeriesMF` in weight `k ≥ 3`, whose constant
coefficient is `δ_{u = 1} · (-Bₖ,φ / (2k))`.

The raised series `E₂^{ψ,φ,t}(z) = E₂^{ψ,φ}(t z)`, at any level `N` with `t u v ∣ N`, lies in
`M₂(N, ψφ)`; it has the same constant coefficient, and at `n = t m > 0` its coefficient is
`σ₁^{ψ,φ}(m)`, the other positive coefficients being zero. For the trivial pair the weight-two
series is not modular, and for `t > 1` `TauCeti.EisensteinSeries.correctedE2` takes its place;
Mathlib's `E₂` has constant term one, and `correctedE2 t = E₂(z) - t E₂(t z)` has constant term
`1 - t` and, for `t > 1`, first coefficient `-24` (for `t = 1` it is `0`).

* `TauCeti.EisensteinSeries.normalizedCharG2MF`: `E₂^{ψ,φ}`, the series normalized to have first
  Fourier coefficient `1`.
* `TauCeti.EisensteinSeries.normalizedCharG2MFRaise`: its level raise `E₂^{ψ,φ,t}`.

* `TauCeti.EisensteinSeries.qExpansion_normalizedCharG2MF_coeff`: the positive coefficients are
  the twisted divisor sums `σ₁^{ψ,φ}`.
* `TauCeti.EisensteinSeries.qExpansion_normalizedCharG2MF_coeff_zero`: the constant coefficient is
  `-B₂,φ / 4` when `u = 1`, and `0` otherwise.
* `TauCeti.EisensteinSeries.normalizedCharG2MFRaise_mem_modFormCharSpace`:
  `E₂^{ψ,φ,t} ∈ M₂(N, ψφ)`.
* `TauCeti.EisensteinSeries.qExpansion_normalizedCharG2MFRaise_coeff` and
  `TauCeti.EisensteinSeries.qExpansion_normalizedCharG2MFRaise_coeff_zero`: the coefficients of
  the raised series.

* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005], §4.6.
* [T. Miyake, *Modular forms*][miyake1989], §7.1, §7.2.
* L. C. Washington, *Introduction to Cyclotomic Fields*, Chapter 4, equation (4.1).
-/

public section

noncomputable section

open Complex ZMod ModularForm Matrix.SpecialLinearGroup CongruenceSubgroup
open UpperHalfPlane hiding I

open scoped Real

namespace TauCeti.EisensteinSeries

variable {u v N t : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)

/-- The normalized weight-two Eisenstein series with character `E₂^{ψ,φ}`: the series
`G₂^{ψ,φ}` scaled by the inverse of its expected first coefficient `-8 π² g(φ⁻¹) / v²`. When the
Gauss sum `g(φ⁻¹)` is nonzero (for instance when `φ` is primitive), `ψ` and `φ` are not both
trivial and `ψ(-1) φ(-1) = 1`, the result has first Fourier coefficient `1`. -/
def normalizedCharG2MF (huv : u * v ∣ N) : ModularForm ((Gamma1 N).map (mapGL ℝ)) 2 :=
  haveI : NeZero v := NeZero.of_dvd (dvd_of_mul_left_dvd huv)
  (-8 * π ^ 2 / v ^ 2 * gaussSum φ⁻¹ stdAddChar)⁻¹ • charG2MF ψ φ huv

/-- The normalized series is `G₂^{ψ,φ}` multiplied by the inverse of its expected first
coefficient. -/
theorem normalizedCharG2MF_def (huv : u * v ∣ N) :
    haveI : NeZero v := NeZero.of_dvd (dvd_of_mul_left_dvd huv)
    normalizedCharG2MF ψ φ huv =
      (-8 * π ^ 2 / v ^ 2 * gaussSum φ⁻¹ stdAddChar)⁻¹ • charG2MF ψ φ huv := (rfl)

/-- The expected first coefficient `-8 π² g(φ⁻¹) / v²` of `G₂^{ψ,φ}` is nonzero when the Gauss
sum `g(φ⁻¹)` is. -/
private lemma normalizedCharG2_scale_ne_zero [NeZero v] (hg : gaussSum φ⁻¹ stdAddChar ≠ 0) :
    (-8 * π ^ 2 / v ^ 2 * gaussSum φ⁻¹ stdAddChar : ℂ) ≠ 0 := by
  refine mul_ne_zero (div_ne_zero ?_ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne v)))) hg
  simp [Real.pi_ne_zero]

/-- **The positive coefficients of `E₂^{ψ,φ}`** are the twisted divisor sums
`σ₁^{ψ,φ}(n) = ∑_{d ∣ n} ψ(n/d) φ(d) d`. -/
theorem qExpansion_normalizedCharG2MF_coeff (huv : u * v ∣ N) (h : ψ ≠ 1 ∨ φ ≠ 1)
    (hpar : ψ (-1) * φ (-1) = 1) (hφ : φ.IsPrimitive) {n : ℕ} (hn : n ≠ 0) :
    (qExpansion 1 (normalizedCharG2MF ψ φ huv)).coeff n =
      DirichletCharacter.twistedDivisorSum 1 ψ φ n := by
  let _ : NeZero v := NeZero.of_dvd (dvd_of_mul_left_dvd huv)
  rw [normalizedCharG2MF_def, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map N),
    PowerSeries.coeff_smul, qExpansion_charG2MF_coeff_of_isPrimitive ψ φ huv h hpar hφ hn,
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (normalizedCharG2_scale_ne_zero φ
      (DirichletCharacter.gaussSum_inv_ne_zero_of_isPrimitive hφ
        (isPrimitive_stdAddChar v))), one_mul]

/-- **The constant coefficient of `E₂^{ψ,φ}`** is `-B₂,φ / 4` when the first modulus is one, and
zero otherwise. Primitivity is needed only for the second character, and no parity condition is
needed: for the wrong parity both sides vanish. -/
-- Rewrite before simplification turns the zeroth coefficient into a constant coefficient.
@[simp↓]
theorem qExpansion_normalizedCharG2MF_coeff_zero (huv : u * v ∣ N) (h : ψ ≠ 1 ∨ φ ≠ 1)
    (hφ : φ.IsPrimitive) :
    haveI : NeZero v := NeZero.of_dvd (dvd_of_mul_left_dvd huv)
    (qExpansion 1 (normalizedCharG2MF ψ φ huv)).coeff 0 =
      if u = 1 then -φ.generalizedBernoulli 2 / 4 else 0 := by
  let _ : NeZero v := NeZero.of_dvd (dvd_of_mul_left_dvd huv)
  obtain hpar | hpar := ne_or_eq (ψ (-1) * φ (-1)) 1
  · -- for the wrong parity the series is zero, and `u = 1` forces `φ` odd, so `B₂,φ = 0`
    rw [normalizedCharG2MF_def, charG2MF_eq_zero ψ φ huv hpar, smul_zero, FunLike.coe_zero,
      UpperHalfPlane.qExpansion_zero, map_zero]
    split_ifs with hu
    · subst u
      rw [Subsingleton.elim (-1 : ZMod 1) 1, map_one, one_mul] at hpar
      have hodd : φ (-1) = -(-1) ^ 2 := by
        rw [φ.even_or_odd.resolve_left hpar, neg_one_sq]
      rw [DirichletCharacter.generalizedBernoulli_eq_zero_of_apply_neg_one_eq_neg
        (by norm_num) hodd, neg_zero, zero_div]
    · rfl
  rw [normalizedCharG2MF_def, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map N),
    PowerSeries.coeff_smul, qExpansion_charG2MF_coeff ψ φ huv h hpar, smul_eq_mul]
  simp only [↓reduceIte]
  split_ifs with hu
  · subst u
    have hψ (a : ZMod 1) : ψ a = 1 := by
      rw [Subsingleton.elim a 1, map_one]
    have hB := φ.inv_normalization_mul_tsum_eq_generalizedBernoulli (k := 2) le_rfl hφ
    have hscale : (2 * (-2 * π * I) ^ 2 / (((2 - 1).factorial : ℂ) * (v : ℂ) ^ 2) *
        gaussSum φ⁻¹ ZMod.stdAddChar) = -8 * π ^ 2 / v ^ 2 * gaussSum φ⁻¹ stdAddChar := by
      push_cast [Nat.factorial_one]
      rw [mul_pow, mul_pow, I_sq]
      ring
    rw [hψ, one_mul]
    push_cast at hB
    rw [hscale] at hB
    norm_num only at hB
    exact hB
  · rw [ψ.map_zero' hu, zero_mul, mul_zero]

/-- **The nebentypus of `E₂^{ψ,φ}`**: `E₂^{ψ,φ} ∈ M₂(N, ψφ)`, the characters being raised to
level `N`. -/
theorem normalizedCharG2MF_mem_modFormCharSpace (huv : u * v ∣ N) :
    normalizedCharG2MF ψ φ huv ∈ modFormCharSpace 2
      (ψ.changeLevel (dvd_of_mul_right_dvd huv) *
        φ.changeLevel (dvd_of_mul_left_dvd huv)).toUnitHom := by
  rw [normalizedCharG2MF_def]
  exact (modFormCharSpace 2 _).smul_mem _ (charG2MF_mem_modFormCharSpace ψ φ huv)

/-! ### Raising the level -/

end TauCeti.EisensteinSeries
