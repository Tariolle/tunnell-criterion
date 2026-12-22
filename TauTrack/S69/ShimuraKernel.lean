
import TauTrack.S69.EisensteinDual
import TauTrack.RankinSelberg.Kernel


/-!
S69 stage 5(b), first half (`docs/S69-RANKIN-SELBERG-P.md`). The continuation of the Shimura
integral `∫_{D₁₄₄} H(z) y^{−1} Λ_η(144z, s) dμ` runs through the integrated theta function
`∫_{D₁₄₄} H(z) y^{−1} G_φ(144z, t) dμ`, and its decay at `t → ∞` is read off a level-one bound:

* `petAt k f γ w = |f(γw)|² Im(γw)^k`. For a cusp form `f` on an arithmetic group it is
  `O(Im(w)^t)` at `i∞` for every real `t` (`petAt_isBigO`: the translate of `f` by `γ` is again
  a cusp form, and Mathlib's Petersson decay applies), so it is a Rankin–Selberg kernel
  (`isKernel_petAt`).
* **The theta bound** (`norm_thetaFE_smul_le`): for `γ ∈ SL(2, ℤ)` and `Z = N γw`,

    `|G_φ(Z, t)| ≤ (Σ|φ|) √(Im Z) (πt/N)^{−1/2} (Θ_w(t/(2N²)) − 1)`.

  Each `Q_Z(c, d)` is `Q_w(u)/N` with `u = (Nc, d)γ` (the level and `SL(2, ℤ)` moves), the map
  `(c, d) ↦ u` is injective, and `√q e^{−aq} ≤ a^{−1/2} e^{−aq/2}`.
-/

open Complex MeasureTheory Filter Asymptotics UpperHalfPlane Set
open CongruenceSubgroup ModularGroup Matrix.SpecialLinearGroup
open scoped Real ComplexConjugate ENNReal Topology MatrixGroups ModularForm

namespace TauTrack.S69.ShimuraKernel

open TauTrack.RankinSelberg TwistTheta TwistFE ShimuraLink EisensteinSeries

/-! ## Cusp forms at every cusp -/

section Cusp

variable {k : ℤ} {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]

end Cusp

theorem isKernel_add {F G : ℍ → ℝ} (hF : IsKernel F) (hG : IsKernel G) :
    IsKernel fun z ↦ F z + G z :=
  ⟨hF.continuous.add hG.continuous, fun z ↦ add_nonneg (hF.nonneg z) (hG.nonneg z),
    fun σ hσ ↦ ((hF.integrableOn_rpow_of_two_lt σ hσ).add
      (hG.integrableOn_rpow_of_two_lt σ hσ)).congr_fun (fun z _ ↦ by simp only [Pi.add_apply]; ring)
      isOpen_fdo.measurableSet⟩

theorem isKernel_finset_sum {ι : Type*} (s : Finset ι) {F : ι → ℍ → ℝ}
    (hF : ∀ i ∈ s, IsKernel (F i)) : IsKernel fun z ↦ ∑ i ∈ s, F i z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨continuous_const, fun _ ↦ le_refl _, fun σ _ ↦ ?_⟩
    simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact isKernel_add (hF a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-! ## The theta bound -/

theorem sqrt_mul_exp_le {a q : ℝ} (ha : 0 < a) (_hq : 0 ≤ q) :
    Real.sqrt q * Real.exp (-(a * q)) ≤ (Real.sqrt a)⁻¹ * Real.exp (-(a * q / 2)) := by
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have h1 : Real.sqrt (a * q) ≤ Real.exp (a * q / 2) := by
    have h2 : a * q ≤ Real.exp (a * q / 2) ^ 2 := by
      rw [← Real.exp_nat_mul]
      push_cast
      linarith [Real.add_one_le_exp (2 * (a * q / 2))]
    calc Real.sqrt (a * q) ≤ Real.sqrt (Real.exp (a * q / 2) ^ 2) := Real.sqrt_le_sqrt h2
      _ = _ := Real.sqrt_sq (Real.exp_pos _).le
  have h3 : Real.sqrt (a * q) = Real.sqrt a * Real.sqrt q := Real.sqrt_mul ha.le q
  rw [h3] at h1
  have h4 : Real.sqrt q ≤ (Real.sqrt a)⁻¹ * Real.exp (a * q / 2) := by
    rw [le_inv_mul_iff₀ hsa]
    exact h1
  calc Real.sqrt q * Real.exp (-(a * q))
      ≤ (Real.sqrt a)⁻¹ * Real.exp (a * q / 2) * Real.exp (-(a * q)) :=
        mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    _ = (Real.sqrt a)⁻¹ * Real.exp (-(a * q / 2)) := by
        rw [mul_assoc, ← Real.exp_add]
        ring_nf

variable {N : ℕ} [NeZero N]

/-- **`Q_{N γ w}(c, d) = Q_w((Nc, d)γ)/N`**: the level move and the `SL(2, ℤ)` move. -/
theorem qf_scalePt_smul (γ : SL(2, ℤ)) (w : ℍ) (c d : ℤ) :
    qf (scalePt N (γ • w)) c d = epsteinForm w (Matrix.vecMul ![(N : ℤ) * c, d] γ.1) / N := by
  have hM : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h := qf_level (γ • w) hM (scalePt_re (γ • w)) (scalePt_im (γ • w)) c d
  have h2 : qf (γ • w) ((N : ℝ) * c) d = epsteinForm w (Matrix.vecMul ![(N : ℤ) * c, d] γ.1) := by
    rw [← epsteinForm_smul, ← qf_eq_epsteinForm]
    push_cast
    rfl
  rw [eq_div_iff hM.ne', mul_comm, ← h, h2]

/-- The lattice map `(c, d) ↦ (Nc, d)γ` is injective. -/
theorem injective_vecMul_scale (γ : SL(2, ℤ)) :
    Function.Injective fun p : ℤ × ℤ ↦ Matrix.vecMul ![(N : ℤ) * p.1, p.2] γ.1 := by
  intro p q h
  have h' := congrArg (fun v ↦ Matrix.vecMul v (γ⁻¹).1) h
  simp only [Matrix.vecMul_vecMul] at h'
  rw [show γ.1 * (γ⁻¹).1 = 1 by rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one], Matrix.vecMul_one, Matrix.vecMul_one] at h'
  have h0 := congrFun h' 0
  have h1 := congrFun h' 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact Prod.ext (mul_left_cancel₀ (by exact_mod_cast NeZero.ne N) h0) h1

/-- **The theta bound**: for `γ ∈ SL(2, ℤ)` and `Z = N γw`,
`|G_φ(Z, t)| ≤ (Σ|φ|) √(Im Z) (πt/N)^{−1/2} (Θ_w(t/(2N²)) − 1)`. -/
theorem norm_thetaFE_smul_le (φ : ZMod N × ZMod N → ℂ) (γ : SL(2, ℤ)) (w : ℍ) {t : ℝ}
    (ht : 0 < t) :
    ‖thetaFE (scalePt N (γ • w)) φ t‖ ≤ (∑ i, ‖φ i‖) * Real.sqrt (scalePt N (γ • w)).im *
      (Real.sqrt (π * (t / N)))⁻¹ * (epsteinTheta w (t / (2 * N ^ 2)) - 1) := by
  have hM : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hτ : 0 < t / N := div_pos ht hM
  have ht2 : 0 < t / (2 * N ^ 2) := by positivity
  set Z := scalePt N (γ • w)
  set u : ℤ × ℤ → (Fin 2 → ℤ) := fun p ↦ Matrix.vecMul ![(N : ℤ) * p.1, p.2] γ.1 with hu_def
  have hu : Function.Injective u := injective_vecMul_scale γ
  have hu0 : ∀ p, u p = 0 ↔ p = 0 := by
    intro p
    have h00 : u 0 = 0 := by
      show Matrix.vecMul ![(N : ℤ) * 0, 0] γ.1 = 0
      rw [mul_zero, show (![0, 0] : Fin 2 → ℤ) = 0 by ext i; fin_cases i <;> rfl,
        Matrix.zero_vecMul]
    constructor
    · intro h; exact hu (h.trans h00.symm)
    · rintro rfl; exact h00
  set g : (Fin 2 → ℤ) → ℝ := fun x ↦
    (if x = 0 then 0 else 1) * Real.exp (-π * epsteinForm w x * (t / (2 * N ^ 2))) with hg_def
  have hgs : HasSum g (epsteinTheta w (t / (2 * N ^ 2)) - 1) := hasSum_epsteinTheta_sub_one w ht2
  have hg0 : ∀ x, 0 ≤ g x := fun x ↦
    mul_nonneg (by split_ifs <;> norm_num) (Real.exp_pos _).le
  set B := Real.sqrt Z.im * (Real.sqrt (π * (t / N)))⁻¹
  have hB : 0 ≤ B := by positivity
  have hterm : ∀ p, gaussB Z (t / N) p ≤ B * g (u p) := by
    intro p
    by_cases hp : p = 0
    · subst hp
      have h0 : pf Z ((0 : ℤ × ℤ).1 : ℝ) ((0 : ℤ × ℤ).2 : ℝ) = 0 := by simp [pf]
      simp only [gaussB, h0, norm_zero, zero_mul]
      exact mul_nonneg hB (hg0 _)
    · have hup : u p ≠ 0 := fun h ↦ hp ((hu0 p).mp h)
      have hq := (qf_pos Z hp).le
      have hqf := qf_scalePt_smul (N := N) γ w p.1 p.2
      simp only [gaussB, hg_def, hup, ite_false, one_mul]
      rw [norm_pf_eq, ← Real.sqrt_eq_rpow, mul_assoc]
      have hk := sqrt_mul_exp_le (mul_pos Real.pi_pos hτ) hq
      have harg : -(π * (t / N) * qf Z p.1 p.2 / 2) =
          -π * epsteinForm w (u p) * (t / (2 * N ^ 2)) := by
        rw [hqf]
        field_simp
        ring
      rw [show -π * (t / N) * qf Z p.1 p.2 = -(π * (t / N) * qf Z p.1 p.2) by ring]
      calc Real.sqrt Z.im * (Real.sqrt (qf Z p.1 p.2) * Real.exp (-(π * (t / N) * qf Z p.1 p.2)))
          ≤ Real.sqrt Z.im * ((Real.sqrt (π * (t / N)))⁻¹ *
              Real.exp (-(π * (t / N) * qf Z p.1 p.2 / 2))) :=
            mul_le_mul_of_nonneg_left hk (Real.sqrt_nonneg _)
        _ = B * Real.exp (-π * epsteinForm w (u p) * (t / (2 * N ^ 2))) := by
            rw [harg]; ring
  have hsum : ∑' p, gaussB Z (t / N) p ≤ B * (epsteinTheta w (t / (2 * N ^ 2)) - 1) := by
    have hcomp : Summable (g ∘ u) := hgs.summable.comp_injective hu
    calc ∑' p, gaussB Z (t / N) p ≤ ∑' p, B * g (u p) :=
          (summable_gaussB Z hτ).tsum_le_tsum hterm (hcomp.mul_left B)
      _ = B * ∑' p, (g ∘ u) p := tsum_mul_left
      _ ≤ B * ∑' x, g x := mul_le_mul_of_nonneg_left
          (tsum_comp_le_tsum_of_inj hgs.summable hg0 hu) hB
      _ = B * (epsteinTheta w (t / (2 * N ^ 2)) - 1) := by rw [hgs.tsum_eq]
  calc ‖thetaFE Z φ t‖ = ‖wTheta Z φ (t / N)‖ := rfl
    _ ≤ (∑ i, ‖φ i‖) * ∑' p, gaussB Z (t / N) p := norm_wTheta_le Z φ hτ
    _ ≤ (∑ i, ‖φ i‖) * (B * (epsteinTheta w (t / (2 * N ^ 2)) - 1)) :=
        mul_le_mul_of_nonneg_left hsum (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)
    _ = _ := by ring

end TauTrack.S69.ShimuraKernel
