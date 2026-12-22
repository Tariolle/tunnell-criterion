
import TauTrack.S56.Ladder32Eta
import TauTrack.S56.CubicSystem


/-!
With `φ = Σ_{t ∈ ℤ} x^{t²}` (`phi`), `φ(−x)` (`thetaS`), `ψ(x²) = Σ_k x^{2k(2k−1)}` (`psiTwo`),
`P = ∏(1 − xⁿ)`, `S = Σ σ(n)xⁿ` and `θ = x·d/dx`:

* `eq_zero_of_thetaD_eq_mul`: a power series `D` with `θD = Z·D`, `Z(0) = 1` and vanishing
  coefficients of `x⁰` and `x¹` is zero.
* `thetaD_thetaS`: `θφ(−x) = φ(−x)·(2S(x²) − 2S(x))`.
* `jacobi_quartic`: **`φ(x)⁴ = φ(−x)⁴ + 16x·ψ(x²)⁴`** (Jacobi). The difference `D` of the two
  sides satisfies `θD = (1 + 8S(x²) − 32S(x⁴))·D`, by the logarithmic derivatives of the three
  series and the two four-square theorems `phi_pow_four`, `thetaS_pow_four`; its first two
  coefficients vanish.
* `four_triangular`: `x·ψ(x²)⁴ = S(x) − 3S(x²) + 2S(x⁴) = Σ_{n odd} σ(n)xⁿ` (Legendre's count of
  representations by four triangular numbers).
* `jacobi_quartic_pent`: the same identity with `ψ(x²) = P(x⁴)²/P(x²)` cleared,
  `(φ⁴ − φ(−x)⁴)·P(x²)⁴ = 16x·P(x⁴)⁸`.
* `thetaS_mul_phi`: `φ(−x)·φ(x)·P(x⁴)² = P(x²)⁴`.
* `lemniscate_deriv_series`: **`θ(φ(−x))·φ − φ(−x)·θφ = −4x·ψ(x²)⁴·φ(−x)·φ`**, with the same
  denominator cleared: the derivative of `φ(−x)/φ(x)`, the coordinate `X` on the quartic
  `X⁴ + Y⁴ = 1`, `Y = 2x^{1/4}ψ(x²)/φ(x)`.

These are the series inputs of `L(η(4z)²η(8z)², 1) = ϖ/4` (`CentralValue32/CentralValue.lean`).
-/

open PowerSeries Finset

set_option linter.deprecated false

namespace TauTrack.CentralValue32

open TauTrack TauTrack.S54 TauTrack.S54.Lattice TauTrack.S56

local notation "P" => pentagonalSeries ℤ
local notation "P₂" => expand 2 two_ne_zero (pentagonalSeries ℤ)
local notation "P₄" => expand 4 four_ne_zero (pentagonalSeries ℤ)
local notation "S" => sigmaS
local notation "S₂" => expand 2 two_ne_zero sigmaS
local notation "S₄" => expand 4 four_ne_zero sigmaS

/-! ### A uniqueness lemma for `θD = Z·D` -/

/-- If `θD = Z·D` with `Z(0) = 1`, and the coefficients of `x⁰` and `x¹` in `D` vanish, then
`D = 0`: the coefficient of `xⁿ` satisfies `(n − 1)·Dₙ = Σ_{k < n} Z_{n−k}·D_k`. -/
theorem eq_zero_of_thetaD_eq_mul {D Z : ℤ⟦X⟧} (h : thetaD D = Z * D)
    (hZ : constantCoeff Z = 1) (h0 : coeff 0 D = 0) (h1 : coeff 1 D = 0) : D = 0 := by
  ext n
  rw [map_zero]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · exact h0
    · exact h1
    · have hc := congrArg (coeff (n + 2)) h
      rw [coeff_thetaD, coeff_mul] at hc
      have hsum : ∑ kl ∈ antidiagonal (n + 2), coeff kl.1 Z * coeff kl.2 D =
          coeff (n + 2) D := by
        rw [Finset.sum_eq_single (0, n + 2)]
        · rw [coeff_zero_eq_constantCoeff_apply, hZ, one_mul]
        · rintro ⟨k, l⟩ hkl hne
          have hkl' := mem_antidiagonal.mp hkl
          have hl : l < n + 2 := by
            rcases Nat.eq_zero_or_pos k with rfl | hk
            · exfalso
              apply hne
              simp only [zero_add] at hkl'
              rw [hkl']
            · simp only at hkl'
              omega
          simp only
          rw [ih l hl, mul_zero]
        · intro hne
          exact absurd (mem_antidiagonal.mpr (zero_add _)) hne
      rw [hsum] at hc
      have h2 : ((n : ℤ) + 1) * coeff (n + 2) D = 0 := by
        push_cast at hc
        linarith
      rcases mul_eq_zero.mp h2 with h3 | h3
      · omega
      · exact h3

/-! ### Logarithmic derivatives and constant terms -/

/-- `θφ(−x) = φ(−x)·(2S(x²) − 2S(x))`. -/
theorem thetaD_thetaS : thetaD thetaS = thetaS * (2 * S₂ - 2 * S) := by
  have hG := pent_sq_eq_thetaS
  have hd := congrArg thetaD hG
  rw [pow_two, thetaD_mul, thetaD_mul] at hd
  have eP := thetaD_pent
  have eP2 := thetaD_pent_expand 2 two_ne_zero
  push_cast at eP2
  refine mul_left_cancel₀ (expand_ne_zero_pent 2 two_ne_zero) ?_
  linear_combination -hd + (2 * P) * eP - thetaS * eP2 - (2 * S) * hG

theorem constantCoeff_sigmaS : constantCoeff sigmaS = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_sigmaS]
  simp

theorem coeff_one_sigmaS : coeff 1 sigmaS = 1 := by
  rw [coeff_sigmaS]
  simp

theorem constantCoeff_psiT : constantCoeff psiT = 1 := by
  have h := congrArg constantCoeff psiT_mul_pent
  rw [map_mul, map_pow, S56.constantCoeff_pent, constantCoeff_expand_pent] at h
  simpa using h

theorem constantCoeff_psiTwo : constantCoeff psiTwo = 1 := by
  rw [psiTwo, constantCoeff_expand, constantCoeff_psiT]

/-! ### Jacobi's quartic identity -/

/-- **Jacobi's quartic identity**: `φ(x)⁴ = φ(−x)⁴ + 16x·ψ(x²)⁴`. -/
theorem jacobi_quartic : phi ^ 4 = thetaS ^ 4 + 16 * X * psiTwo ^ 4 := by
  have ha := phi_pow_four
  have hb := thetaS_pow_four
  simp only [map_ofNat] at ha hb
  have key : phi ^ 4 - thetaS ^ 4 - 16 * X * psiTwo ^ 4 = 0 := by
    refine eq_zero_of_thetaD_eq_mul (Z := 1 + 8 * S₂ - 32 * S₄) ?_ ?_ ?_ ?_
    · have c16 : (16 : ℤ⟦X⟧) = C 16 := by simp
      have e4 : ∀ f : ℤ⟦X⟧, thetaD (f ^ 4) = 4 * f ^ 3 * thetaD f := fun f ↦ by
        have h := thetaD_pow f 3
        push_cast at h
        exact h
      rw [thetaD_sub, thetaD_sub, e4, e4, c16, mul_assoc (C 16), thetaD_const_mul, thetaD_mul, e4,
        S56.thetaD_X, thetaD_phi, thetaD_thetaS, thetaD_psiTwo]
      simp only [map_ofNat]
      linear_combination (phi ^ 4) * hb - (thetaS ^ 4) * ha
    · simp [constantCoeff_expand, constantCoeff_sigmaS]
    · rw [ha, hb]
      simp [constantCoeff_sigmaS]
    · rw [ha, hb]
      have h16 : coeff 1 (16 * X * psiTwo ^ 4 : ℤ⟦X⟧) = 16 := by
        have c16 : (16 : ℤ⟦X⟧) = C 16 := by simp
        rw [c16, mul_assoc, coeff_C_mul, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply,
          map_pow, constantCoeff_psiTwo]
        norm_num
      have c8 : (8 : ℤ⟦X⟧) = C 8 := by simp
      have c32 : (32 : ℤ⟦X⟧) = C 32 := by simp
      have c48 : (48 : ℤ⟦X⟧) = C 48 := by simp
      have c64 : (64 : ℤ⟦X⟧) = C 64 := by simp
      rw [map_sub, map_sub, h16, c8, c32, c48, c64]
      simp only [map_sub, map_add, coeff_C_mul, coeff_expand, coeff_one_sigmaS, coeff_one]
      norm_num
  linear_combination key

/-- Jacobi's quartic identity with `ψ(x²) = P(x⁴)²/P(x²)` cleared:
`(φ⁴ − φ(−x)⁴)·P(x²)⁴ = 16x·P(x⁴)⁸`. -/
theorem jacobi_quartic_pent : (phi ^ 4 - thetaS ^ 4) * P₂ ^ 4 = 16 * X * P₄ ^ 8 := by
  have hJ := jacobi_quartic
  have h5 := psiTwo_mul_pent
  linear_combination (P₂ ^ 4) * hJ +
    (16 * X * (psiTwo * P₂ + P₄ ^ 2) * ((psiTwo * P₂) ^ 2 + (P₄ ^ 2) ^ 2)) * h5

/-- `φ(−x)·φ(x)·P(x⁴)² = P(x²)⁴`. -/
theorem thetaS_mul_phi : thetaS * phi * P₄ ^ 2 = P₂ ^ 4 := by
  have hG := pent_sq_eq_thetaS
  have hphi := phi_mul_pent
  refine mul_left_cancel₀ (expand_ne_zero_pent 2 two_ne_zero) ?_
  linear_combination hphi - (phi * P₄ ^ 2) * hG

/-! ### The derivative of `φ(−x)/φ(x)` -/

/-- **`θ(φ(−x))·φ − φ(−x)·θφ = −4x·ψ(x²)⁴·φ(−x)·φ`**, times `P(x²)⁴`. -/
theorem lemniscate_deriv_series :
    (thetaD thetaS * phi - thetaS * thetaD phi) * P₂ ^ 4 =
      -(4 * X * P₄ ^ 8 * thetaS * phi) := by
  have ha := phi_pow_four
  have hb := thetaS_pow_four
  simp only [map_ofNat] at ha hb
  have hJ := jacobi_quartic_pent
  rw [thetaD_thetaS, thetaD_phi]
  simp only [map_ofNat]
  have h4 : (4 : ℤ⟦X⟧) ≠ 0 := by
    have c4 : (4 : ℤ⟦X⟧) = C 4 := by simp
    rw [c4]
    exact C_ne_zero' (by norm_num)
  refine mul_left_cancel₀ h4 ?_
  linear_combination (-(thetaS * phi)) * hJ + (thetaS * phi * P₂ ^ 4) * ha -
    (thetaS * phi * P₂ ^ 4) * hb

end TauTrack.CentralValue32
