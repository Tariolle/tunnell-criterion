
import TauTrack.S56.Ladder32
import TauTrack.S56.EulerSigma
import TauTrack.S54.LambertGauss


/-!
The lattice points are `α = −m + 2k·i`, `m ≡ 2k − 1 (mod 4)`, of norm `N = m² + 4k²`
(`gaussFibre`, `rung4` in `Ladder32.lean`).

* `rung4_three`: **`Σ α³·q^{N(α)} = η(4z)²η(8z)²·𝓔(4z)`**, with
  `𝓔 = 1 + 24·Σ (σ(n) − 2σ(n/2)) xⁿ` (`eisTwo`), the Eisenstein series of weight 2 and level 2.
  The curve is `f·g` with `f = q·P(q⁸)³` (Jacobi) and `g = Σ (−1)^t q^{4t²}` (Gauss); the cubic weight
  `−m(m² − 12k²)` is the first bracket `θ(fg) − 4·f·θg`, and Euler's `θP = −P·Σσ(n)xⁿ`
  (`thetaD_pent`) with Gauss's `P² = P(x²)·g` turns the bracket into `𝓔`.
* `rung4_four_bracket`: **`Σ α⁴·q^{N(α)} = q·(Ψ² + 16·Ψ·θΨ + 96·(θΨ)² − 32·Ψ·θ²Ψ)(q⁴)`**, the second
  bracket of `Ψ = Σ_k x^{k(2k−1)} = Σ_{n ≥ 0} x^{n(n+1)/2}` with itself. The points
  `β = (1 + i)·ᾱ·(unit) = (4k − 1) + (4l − 1)i` are the lattice points, once each.
* `psiT_mul_pent`: `Ψ·P = P(x²)²` (Gauss), and `thetaD_psiT`: `θΨ = Ψ·(S − 4·S(x²))`, `S = Σσ(n)xⁿ`.
* `rung4_four`: under Ramanujan's identity (`RamanujanSigma`),
  **`9·Σ α⁴·q^{N(α)} = q·(Ψ²·(2𝓔² + 8·E₄(x²) − E₄(x)))(q⁴)`**, `E₄ = 1 + 240·Σσ₃(n)xⁿ`.

S56 stage 2 at `i` (`docs/S56-PLAN.md`).
-/

open PowerSeries Finset

set_option linter.deprecated false

namespace TauTrack.S56

open TauTrack.S54 TauTrack.S54.Lattice

local notation "P" => pentagonalSeries ℤ

/-! ### Rung 3 -/

theorem thetaD_pent_expand (k : ℕ) (hk : k ≠ 0) :
    thetaD (expand k hk P) = -((k : ℤ⟦X⟧) * (expand k hk P * expand k hk sigmaS)) := by
  rw [thetaD_expand, thetaD_pent, map_neg, map_mul, mul_neg, map_natCast]

/-! ### Rung 4: the second bracket of `Ψ` -/

/-- `Ψ = Σ_{k ∈ ℤ} x^{k(2k−1)} = Σ_{n ≥ 0} x^{n(n+1)/2}`. -/
noncomputable def psiT : ℤ⟦X⟧ := ser pen4 fun _ ↦ 1

/-! ### `Ψ·P = P(x²)²` and the logarithmic derivative of `Ψ` -/

theorem sg_pen4 (k : ℤ) : sg (pen4 k) = sg k := by
  have h : pen4 k = k + 2 * (k * (k - 1)) := by unfold pen4; ring
  rw [h, sg_add, sg_two_mul, mul_one]

/-- `Ψ(x) = T(−x)`, with `T = Σ (−1)^k x^{k(2k−1)}` (`gaussT`). -/
theorem rescale_gaussT : rescale (-1 : ℤ) gaussT = psiT := by
  rw [gaussT, rescale_ser, psiT]
  exact ser_congr fun k ↦ by rw [sg_pen4, sg_mul_self]

theorem constantCoeff_pent : constantCoeff (pentagonalSeries ℤ) = 1 := by
  have h := coeff_pentagonalSeries_pentagonal (R := ℤ) 0
  have h0 : pentagonal 0 = 0 := by decide
  rw [h0, coeff_zero_eq_constantCoeff_apply] at h
  rw [h]; simp

theorem constantCoeff_expand_pent (k : ℕ) (hk : k ≠ 0) : constantCoeff (expand k hk P) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_expand, if_pos (dvd_zero k), Nat.zero_div,
    coeff_zero_eq_constantCoeff_apply, constantCoeff_pent]

theorem expand_ne_zero_pent (k : ℕ) (hk : k ≠ 0) : expand k hk P ≠ 0 := by
  intro h
  have := congrArg constantCoeff h
  rw [constantCoeff_expand_pent, map_zero] at this
  exact one_ne_zero this

/-- `P(−x)·P(x)·P(x⁴) = P(x²)³`. -/
theorem pent_neg_mul :
    rescale (-1 : ℤ) P * P * expand 4 (by norm_num) P = expand 2 two_ne_zero P ^ 3 := by
  have e4 : expand 4 (by norm_num) P = expand 2 two_ne_zero (expand 2 two_ne_zero P) :=
    expand_mul 2 two_ne_zero 2 two_ne_zero P
  have h0 := pent_sq_eq_thetaS
  have h3 := congrArg (rescale (-1 : ℤ)) pent_sq_eq_thetaS
  rw [map_pow, map_mul, rescale_expand_two, rescale_thetaS] at h3
  have h4 := thetaS_mul_phi
  have h5 := congrArg (expand 2 two_ne_zero) pent_sq_eq_thetaS
  rw [map_pow, map_mul, ← e4] at h5
  have hsq : (rescale (-1 : ℤ) P * P * expand 4 (by norm_num) P) ^ 2 =
      (expand 2 two_ne_zero P ^ 3) ^ 2 := by
    linear_combination (P ^ 2 * expand 4 (by norm_num) P ^ 2) * h3 +
      (expand 2 two_ne_zero P * phi * expand 4 (by norm_num) P ^ 2) * h0 +
      (expand 2 two_ne_zero P ^ 2 * expand 4 (by norm_num) P ^ 2) * h4 -
      (expand 2 two_ne_zero P ^ 2 * (expand 2 two_ne_zero P ^ 2 +
        expand 4 (by norm_num) P * expand 2 two_ne_zero thetaS)) * h5
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  · exfalso
    have hc := congrArg constantCoeff h
    have hm : constantCoeff (rescale (-1 : ℤ) P) = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
        coeff_zero_eq_constantCoeff_apply, constantCoeff_pent]
    rw [map_mul, map_mul, map_neg, map_pow, hm, constantCoeff_pent, constantCoeff_expand_pent,
      constantCoeff_expand_pent] at hc
    norm_num at hc

/-- **Gauss**: `Ψ·P = P(x²)²`. -/
theorem psiT_mul_pent : psiT * P = expand 2 two_ne_zero P ^ 2 := by
  have h2 := congrArg (rescale (-1 : ℤ)) gaussT_mul_expand
  rw [map_mul, map_mul, rescale_gaussT, rescale_expand_two] at h2
  have e4 : expand 4 (by norm_num) P = expand 2 two_ne_zero (expand 2 two_ne_zero P) :=
    expand_mul 2 two_ne_zero 2 two_ne_zero P
  rw [e4, rescale_expand_two, ← e4] at h2
  have h6 := pent_neg_mul
  have hne : expand 2 two_ne_zero P * expand 4 (by norm_num) P ≠ 0 :=
    mul_ne_zero (expand_ne_zero_pent 2 two_ne_zero) (expand_ne_zero_pent 4 (by norm_num))
  refine mul_right_cancel₀ hne ?_
  linear_combination (P * expand 4 (by norm_num) P) * h2 + expand 4 (by norm_num) P * h6

/-- `θΨ = Ψ·(S − 4·S(x²))`, `S = Σ σ(n)xⁿ`. -/
theorem thetaD_psiT :
    thetaD psiT = psiT * (sigmaS - C 4 * expand 2 two_ne_zero sigmaS) := by
  have h5 := psiT_mul_pent
  have hd := congrArg thetaD h5
  rw [pow_two, thetaD_mul, thetaD_mul] at hd
  have eP := thetaD_pent
  have eP2 := thetaD_pent_expand 2 two_ne_zero
  have c4 : (C 4 : ℤ⟦X⟧) = 4 := by simp
  rw [c4]
  push_cast at eP2
  refine mul_right_cancel₀ pentagonalSeries_ne_zero ?_
  linear_combination hd - psiT * eP + (2 * expand 2 two_ne_zero P) * eP2 +
    (4 * expand 2 two_ne_zero sigmaS) * h5

end TauTrack.S56
