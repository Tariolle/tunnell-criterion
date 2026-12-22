
import TauTrack.S69.ShimuraInputs


/-!
S69 stage 5(a) (`docs/S69-RANKIN-SELBERG-P.md`). Write `B(Z, s) = Σ_{(c,d) ∈ ℤ²} χ₋₄(d) P_Z(c,d)
Q_Z(c,d)^{−s}` (stage 3's `twistSeries` with `chiWeight`, `N = 4`) and `Λ_B(Z, s) = 4^s π^{−s} Γ(s)
B(Z, s)` (`completedTwist`). Three lattice-sum facts:

* **the 3-part of `η`** (`twistSeries_eta_eq`): `η = χ₋₄ · [3 ∤ d]` and `χ₋₄(3) = −1`, so
  `Σ η(d) P_Z Q_Z^{−s} = B(Z, s) + 3^{1−s} B(Z/3, s)` (from `P_Z(c, 3d) = 3 P_{Z/3}(c, d)`,
  `Q_Z(c, 3d) = 3 Q_{Z/3}(c, d)`);
* **the swap** (`twistSeries_negInv`): at `−1/Z`, `P_{−1/Z}(c, d) = P_Z(d, −c)/Z̄` and
  `Q_{−1/Z}(c, d) = Q_Z(d, −c)`, so the roles of `c` and `d` change;
* **the scale** (`twistSeries_cusp_eq`): `Σ_{4 ∣ c} χ₋₄(d) P_W Q_W^{−s} = 4^{−s} B(4W, s)`.

With stage 3's `completedTwist_chi_two_sub` they give the **`W₄` self-duality of `B`**
(`completedTwist_chi_W4`):

  `Λ_B(Z, 2 − s) = 2i Z̄ 4^{−s} Λ_B(−4/Z, s)`   for every `s`,

and for the level-144 series of the unfolding (`completedTwist_eta_two_sub`), with `Z = 144z`,

  `Λ_η(Z, 2 − s) = 36^{2−s} · 2i Z̄ 4^{−s} [Λ_B(−4/Z, s) + 3^{s−2} Λ_B(−12/Z, s)]`,

that is, the dual of `E_η(z, ·)` lives at the points `−1/(36z)` and `−1/(12z)`. The identities
for every `s` come from `Re s > 3/2` by the identity theorem, since all `Λ` are entire.
-/

open Complex
open scoped UpperHalfPlane ComplexConjugate Real

namespace TauTrack.S69.EisensteinDual

open TwistTheta TwistFE ShimuraInputs

/-! ### Points -/

/-! ### `P` and `Q` under the three moves -/

/-! ### Summability -/

variable {N : ℕ} [NeZero N]

/-- The terms of `twistSeries` are summable for `Re s > 3/2`. -/
theorem summable_twistTerm (Z : ℍ) (φ : ZMod N × ZMod N → ℂ) {s : ℂ} (hs : 3 / 2 < s.re) :
    Summable fun p : ℤ × ℤ ↦
      φ ((p.1 : ZMod N), (p.2 : ZMod N)) * pf Z p.1 p.2 / ((qf Z p.1 p.2 : ℝ) : ℂ) ^ s := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hs0 : s ≠ 0 := fun h ↦ by rw [h] at hs; norm_num at hs
  have hΓ : Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hπ : (π : ℂ) ^ (-s) ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast Real.pi_ne_zero))
  have hNs : (N : ℂ) ^ s ≠ 0 :=
    cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast NeZero.ne N))
  have h := ((hasSum_mellin_thetaFE Z φ hs).summable).mul_left
    (((π : ℂ) ^ (-s) * Gamma s * (N : ℂ) ^ s)⁻¹)
  refine h.congr fun p ↦ ?_
  rw [ofReal_div, div_cpow_ofReal_nonneg (qf_nonneg Z _ _) hN]
  rcases eq_or_ne (((qf Z p.1 p.2 : ℝ) : ℂ) ^ s) 0 with h0 | h0
  · rw [h0]
    simp
  · field_simp
    push_cast
    ring

/-! ### The swap `Z ↦ −1/Z` -/

/-! ### The scale `4 ∣ c` -/

/-! ### The 3-part of `η` -/

/-! ### Completed functions and the identity theorem -/

/-- Two entire functions that agree on a right half-plane agree everywhere. -/
theorem eq_of_eq_on_re_gt {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (a : ℝ) (h : ∀ s : ℂ, a < s.re → f s = g s) (s : ℂ) : f s = g s := by
  have h1 : AnalyticOnNhd ℂ f Set.univ := Complex.analyticOnNhd_univ_iff_differentiable.mpr hf
  have h2 : AnalyticOnNhd ℂ g Set.univ := Complex.analyticOnNhd_univ_iff_differentiable.mpr hg
  set z₀ : ℂ := ((a + 1 : ℝ) : ℂ)
  have hev : f =ᶠ[nhds z₀] g := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨{z : ℂ | a < z.re}, (isOpen_lt continuous_const Complex.continuous_re).mem_nhds ?_,
        fun z hz ↦ h z hz⟩
    simp [z₀]
  exact h1.eqOn_of_preconnected_of_eventuallyEq h2 isPreconnected_univ (Set.mem_univ z₀) hev
    (Set.mem_univ s)

theorem differentiable_const_cpow {c : ℂ} (hc : c ≠ 0) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ fun s ↦ c ^ f s :=
  fun s ↦ (hf s).const_cpow (Or.inl hc)

end TauTrack.S69.EisensteinDual
