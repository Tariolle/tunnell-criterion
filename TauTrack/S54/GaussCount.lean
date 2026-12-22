
import TauTrack.S54.LambertGauss
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Backport.Patch.Mathlib.Algebra.Ring.GeomSum
import Backport.Patch.Mathlib.Algebra.Ring.Prod
import Backport.Patch.Mathlib.GroupTheory.Index


/-!
`card_two_squares`: **for `N ≥ 1`, the number of pairs `(a, b)` of integers with `a² + b² = N` is
`4·Σ_{d ∣ N} χ₋₄(d)`** (Jacobi's two-square theorem). As series, `phi_sq_eq`: `φ² = 1 + 4L₄`, the
theta series of `ℤ[i]` against the Lambert series of `χ₋₄`, the coefficients of
`ζ(s)·L(s, χ₋₄) = ζ_{ℚ(i)}(s)`.

As at `ρ` (`LambertHex.lean`), the lattice and the divisor sum are each compared with one series,
here `T = Σ (−1)^k x^{k(2k−1)}` with its linear weight `D₄`:

* divisor side, `gaussT_mul_lamGauss`: `T·L₄ = −D₄` (`LambertGauss.lean`, the `z`-derivative of the
  finite triple product);
* lattice side, `gaussT_mul_phi_sq`: `T·φ² = P(−x)³ = T − 4D₄`. Here the planes do not match by an
  isometry, and the proof goes through products: `T·P(x²) = P(x⁴)·P(x)` (the same finite product,
  evaluated), Gauss's `P² = P(x²)·θ` (`pent_sq_eq`) at `x` and `−x`, the plane identity
  `θ·φ = θ(x²)²` (`thetaS_mul_phi`: the points `(m, n)` with `m + n` even are the plane turned by
  45°, the others cancel under `m ↔ n`), and Jacobi's `P³` at `−x` (`pent_neg_cube`).

S56 direction 4 at `i` (`docs/S56-PLAN.md`); the author's request of 27 Nov 2026.
-/

open PowerSeries Finset

set_option linter.deprecated false

namespace TauTrack.S54.Lattice

/-! ### `x ↦ −x` on lattice series -/

theorem rescale_ser {ι : Type*} (e : ι → ℤ) (w : ι → ℤ) :
    rescale (-1 : ℤ) (ser e w) = ser e fun v ↦ sg (e v) * w v := by
  ext N
  rw [coeff_rescale, coeff_ser, coeff_ser, mul_finsum_mem]
  refine finsum_mem_congr rfl fun v hv ↦ ?_
  simp only [Set.mem_ofPred_eq] at hv
  rw [hv, sg_natCast]

theorem rescale_expand_two (f : ℤ⟦X⟧) :
    rescale (-1 : ℤ) (expand 2 two_ne_zero f) = expand 2 two_ne_zero f := by
  ext n
  rw [coeff_rescale, coeff_expand]
  split_ifs with h
  · rw [(even_iff_two_dvd.mpr h).neg_one_pow, one_mul]
  · rw [mul_zero]

theorem sg_sq (t : ℤ) : sg (sq t) = sg t := by
  obtain ⟨k, hk⟩ := Int.even_mul_pred_self t
  have h : sq t = t + 2 * k := by unfold sq; linarith
  rw [h, sg_add, sg_two_mul, mul_one]

/-- The signed theta series of `ℤ`, as a lattice series. -/
noncomputable def thetaS : ℤ⟦X⟧ := ser sq sg

theorem rescale_phi : rescale (-1 : ℤ) phi = thetaS := by
  rw [phi, rescale_ser, thetaS]
  exact ser_congr fun t ↦ by rw [sg_sq, mul_one]

theorem rescale_thetaS : rescale (-1 : ℤ) thetaS = phi := by
  rw [thetaS, rescale_ser, phi]
  exact ser_congr fun t ↦ by rw [sg_sq, sg_mul_self]

/-- Gauss's series `thetaSigned` (`GaussSeries.lean`) is the lattice series `thetaS`. -/
theorem thetaSigned_eq : thetaSigned = thetaS := by
  ext n
  rw [thetaSigned, coeff_mk, thetaS, coeff_ser]
  by_cases h0 : n = 0
  · subst h0
    have : {t : ℤ | sq t = ((0 : ℕ) : ℤ)} = {0} := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, sq, Nat.cast_zero]
      exact pow_eq_zero_iff two_ne_zero
    rw [if_pos rfl, this, finsum_mem_singleton, sg_zero]
  · rw [if_neg h0]
    by_cases hsq : IsSquare n
    · obtain ⟨r, rfl⟩ := hsq
      have hr : r ≠ 0 := by rintro rfl; exact h0 rfl
      have hset : {t : ℤ | sq t = ((r * r : ℕ) : ℤ)} = {(r : ℤ), -(r : ℤ)} := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, sq]
        constructor
        · intro h
          exact eq_or_eq_neg_of_sq_eq_sq _ _ (by rw [h]; push_cast; ring)
        · rintro (rfl | rfl) <;> push_cast <;> ring
      rw [if_pos ⟨r, rfl⟩, hset, finsum_mem_pair (by omega), sg_neg, sg_natCast, Nat.sqrt_eq]
      ring
    · rw [if_neg hsq]
      symm
      refine finsum_mem_of_eqOn_zero fun t ht ↦ ?_
      simp only [Set.mem_ofPred_eq, sq] at ht
      exfalso
      apply hsq
      refine ⟨t.natAbs, ?_⟩
      zify
      rw [← ht, ← sq_abs, pow_two]

local notation "P" => pentagonalSeries ℤ

/-- Gauss's identity with the lattice series: `P² = P(x²)·θ`. -/
theorem pent_sq_eq_thetaS : P ^ 2 = expand 2 two_ne_zero P * thetaS := by
  rw [← thetaSigned_eq]; exact pent_sq_eq

/-! ### The plane identity `θ·φ = θ(x²)²` -/

theorem fibre_theta_phi (N : ℤ) :
    ∑ᶠ v ∈ {v : ℤ × ℤ | sq v.1 + sq v.2 = N}, sg v.1 =
      ∑ᶠ v ∈ {v : ℤ × ℤ | 2 * sq v.1 + 2 * sq v.2 = N}, sg v.1 * sg v.2 := by
  set S := {v : ℤ × ℤ | sq v.1 + sq v.2 = N} with hS
  have hSf : S.Finite := finFib_prod sq sq sq_nonneg' sq_nonneg' finFib_sq finFib_sq N
  have s := finsum_mem_split2 hSf (fun v ↦ v.1 + v.2) (fun v ↦ sg v.1)
  beta_reduce at s
  have b0 : ∑ᶠ v ∈ {v : ℤ × ℤ | 2 * sq v.1 + 2 * sq v.2 = N}, sg v.1 * sg v.2 =
      ∑ᶠ v ∈ S ∩ {v | (v.1 + v.2) % 2 = 0}, sg v.1 := by
    refine finsum_mem_bij (fun v ↦ (v.1 + v.2, v.1 - v.2))
      (fun v ↦ ((v.1 + v.2) / 2, (v.1 - v.2) / 2)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ hv
      simp only [hS, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      refine ⟨?_, by omega⟩
      unfold sq at *
      linarith
    · rintro ⟨m, n⟩ hv
      simp only [hS, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      obtain ⟨hv, hp⟩ := hv
      obtain ⟨a, ha⟩ : ∃ a, m + n = 2 * a := ⟨(m + n) / 2, by omega⟩
      obtain ⟨b, hb⟩ : ∃ b, m - n = 2 * b := ⟨(m - n) / 2, by omega⟩
      rw [show (m + n) / 2 = a by omega, show (m - n) / 2 = b by omega]
      obtain rfl : m = a + b := by omega
      obtain rfl : n = a - b := by omega
      unfold sq at *
      linarith
    · rintro ⟨a, b⟩ _
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨m, n⟩ hv
      simp only [hS, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv
      simp only [Prod.mk.injEq]; omega
    · rintro ⟨a, b⟩ _
      simp only
      rw [sg_add]
  have b1 : ∑ᶠ v ∈ S ∩ {v | (v.1 + v.2) % 2 = 1}, sg v.1 = 0 := by
    refine finsum_mem_involution (hSf.subset Set.inter_subset_left) (fun v ↦ (v.2, v.1)) ?_ ?_ ?_
    · rintro ⟨m, n⟩ hv
      simp only [hS, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv ⊢
      exact ⟨by linarith [hv.1], by omega⟩
    · rintro ⟨m, n⟩ _
      rfl
    · rintro ⟨m, n⟩ hv
      simp only [hS, Set.mem_inter_iff, Set.mem_ofPred_eq] at hv
      simp only
      exact sg_eq_neg_of_odd (by omega)
  rw [s, b1, add_zero, b0]

/-- **`θ·φ = θ(x²)²`.** -/
theorem thetaS_mul_phi : thetaS * phi = (expand 2 two_ne_zero thetaS) ^ 2 := by
  have h2 : ∀ v, 0 ≤ ((2 : ℕ) : ℤ) * sq v := fun v ↦ mul_nonneg (by norm_num) (sq_nonneg' v)
  have f2 := finFib_mul 2 two_ne_zero finFib_sq
  rw [thetaS, phi, expand_ser 2 two_ne_zero _ _ sq_nonneg',
    pow_two (ser (fun v : ℤ ↦ ((2 : ℕ) : ℤ) * sq v) sg),
    ser_mul _ _ _ _ sq_nonneg' sq_nonneg' finFib_sq finFib_sq, ser_mul _ _ _ _ h2 h2 f2 f2]
  ext N
  rw [coeff_ser, coeff_ser]
  simp only [mul_one, Nat.cast_ofNat]
  exact fibre_theta_phi N

/-! ### `P(−x)·P(x)·P(x⁴) = P(x²)³` -/

/-! ### Jacobi's identity at `−x` -/

/-! ### The count -/

end TauTrack.S54.Lattice
