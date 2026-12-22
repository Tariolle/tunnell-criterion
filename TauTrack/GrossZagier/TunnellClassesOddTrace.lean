
import TauTrack.GrossZagier.TunnellClassesOddCoeff

set_option maxHeartbeats 1600000


/-!
Let `D = D₂·D_o` be a negative fundamental discriminant as in `TunnellClassesOddCoeff`
(`OddSplit`), `e` a natural number prime to `D_o` and `L = e·|D₂|`. For a form `T` of level
`Γ₀(L·|D_o|)` with `T(z) = C·Θ_K(z)·Θ_K(e z)`, the trace of `T` to `Γ₀(L)` has the Fourier
coefficients

`C·( c₀·r_K(m) + [e ∣ m]·c₀·r_K(m/e) + Σ_{n₁ + e n₂ = m|D_o|} Σ_{D_o = D₁D₂'} … )`

(`oddTraceRHS`, formula (F) of `docs/TUNNELL-CLASSES-1-2.md`): the boundary is half of the
boundary of Gross's Proposition 9.3, because only the identity coset of `Γ₀(L·|D_o|)` in `Γ₀(L)`
has a constant term at `∞` (the others are not upper triangular modulo `|D₂|`... they are upper
triangular modulo `|D₂|` but not modulo `|D_o|`), and the interior is the genus sum over the
splittings of `D_o` alone, twisted by `χ_{D₂}` on the codivisors.

* `thetaKProd_slash_hasSum_odd`: the expansion of `(Θ_K(z)Θ_K(e z)) ∣ γ` for `γ ∈ Γ₀(L)`.
* `qExpansion_traceMF_coeff_eq_sum_oddAvg`: the coefficients of the trace as sums of averages.
* `sum_oddAvg_eq_oddTraceRHS`: the evaluation of these sums.
* `qExpansion_traceMF_odd_coeff`: the result.
-/

open Complex ModularForm UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.GrossZagier.RankinSelbergOne
open TauTrack.GrossZagier.GrossTraceAllD
open TauTrack.GrossZagier.GrossTraceLocal
open TauTrack.CentralValue32
open scoped MatrixGroups

namespace TauTrack.GrossZagier.TunnellClasses

variable {D D₂ Do : ℤ} [NeZero D.natAbs] [NeZero D₂.natAbs] [NeZero Do.natAbs]

/-- **Formula (F)**: the `m`-th Fourier coefficient of the trace of `Θ_K(z)·Θ_K(N z)` from
`Γ₀(N|D₂||D_o|)` to `Γ₀(N|D₂|)`, for `D = D₂·D_o`; `w` is `χ_{D₂}` on natural numbers. -/
noncomputable def oddTraceRHS (N : ℕ) (hD : Int.IsFundamentalDiscr D)
    (hDo : Int.IsFundamentalDiscr Do) (w : ℕ → ℂ) (m : ℕ) : ℂ :=
  if m = 0 then thetaKConstTerm hD ^ 2
  else thetaKConstTerm hD * rK hD m +
    (if N ∣ m then thetaKConstTerm hD * rK hD (m / N) else 0) +
    genusInteriorTw N hDo w (m * Do.natAbs)

/-- The coefficients of `(Θ_K(z)·Θ_K(e z)) ∣ γ` in `e(z/|D|)`, up to the sign `χ_{D₂}(d)²`. -/
noncomputable def oddProdCoeff (hD : Int.IsFundamentalDiscr D) (hD₂ : Int.IsFundamentalDiscr D₂)
    (hDo : Int.IsFundamentalDiscr Do) (e : ℕ) (he : Nat.Coprime e Do.natAbs)
    (A : SL(2, ZMod Do.natAbs)) (k : ℕ) : ℂ :=
  ∑ n₂ ∈ Finset.range (k / e + 1),
    oddCoeff hD hD₂ hDo A (k - e * n₂) * oddCoeff hD hD₂ hDo (conjN e he A) n₂

variable {hD : Int.IsFundamentalDiscr D} {hD₂ : Int.IsFundamentalDiscr D₂}
  {hDo : Int.IsFundamentalDiscr Do}

/-- The expansion of `(Θ_K(z)·Θ_K(e z)) ∣ γ` for `γ ∈ Γ₀(e|D₂|)`. -/
theorem thetaKProd_slash_hasSum_odd (h : OddSplit hD hD₂ hDo) (e : ℕ) [NeZero e]
    (he : Nat.Coprime e Do.natAbs) {γ : SL(2, ℤ)}
    (hγ : ((e : ℤ) * (D₂.natAbs : ℤ)) ∣ γ 1 0) (z : ℍ) :
    HasSum
      (fun k : ℕ ↦
        oddProdCoeff hD hD₂ hDo e he
          (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod Do.natAbs)) γ⁻¹) k *
        Function.Periodic.qParam (D.natAbs : ℝ) (z : ℂ) ^ k)
      (((⇑(thetaKProd e hD) : ℍ → ℂ) ∣[(2 : ℤ)] γ) z) := by
  have hN : (e : ℤ) ∣ γ 1 0 := (dvd_mul_right _ _).trans hγ
  have ha : (D₂.natAbs : ℤ) ∣ γ 1 0 := (dvd_mul_left _ _).trans hγ
  have he0 : (e : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne e
  have hεε : chiD hD₂ ((γ 0 0 : ℤ) : ZMod D₂.natAbs) * chiD hD₂ ((γ 0 0 : ℤ) : ZMod D₂.natAbs) =
      1 := by
    have hu : IsUnit ((γ 0 0 : ℤ) : ZMod D₂.natAbs) := by
      have hdet := γ.det_coe
      rw [Matrix.det_fin_two] at hdet
      have h10 : ((γ 1 0 : ℤ) : ZMod D₂.natAbs) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ha
      have hc := congrArg (Int.cast : ℤ → ZMod D₂.natAbs) hdet
      push_cast at hc
      rw [h10, mul_zero, sub_zero] at hc
      exact isUnit_iff_exists_inv.mpr ⟨_, hc⟩
    obtain ⟨u, hu⟩ := hu
    have hsq := TauTrack.S75.TwistFricke.apply_mul_self_of_isQuadratic (chiD_isQuadratic hD₂) u
    rwa [hu] at hsq
  have e11 : γ⁻¹ 1 1 = γ 0 0 := by
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
    rfl
  have e10 : γ⁻¹ 1 0 = -γ 1 0 := by
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
    rfl
  have h1 := thetaK_slash_hasSum h.neg hD γ z
  have h1' : HasSum
      (fun n : ℕ ↦ (chiD hD₂ ((γ 0 0 : ℤ) : ZMod D₂.natAbs) *
          oddCoeff hD hD₂ hDo
            (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod Do.natAbs)) γ⁻¹) n) *
        Function.Periodic.qParam (D.natAbs : ℝ) (z : ℂ) ^ n)
      (((⇑(thetaK hD) : ℍ → ℂ) ∣[(1 : ℤ)] γ) z) := by
    refine h1.congr_fun fun n ↦ ?_
    rw [thetaKCoeff_map_eq_oddCoeff h γ⁻¹ (by rw [e10]; exact (dvd_neg).mpr ha) n, e11]
  have h2 := thetaK_slash_hasSum h.neg hD (conjScale e hN) (TauCeti.scaleGL e • z)
  have ha' : (D₂.natAbs : ℤ) ∣ (conjScale e hN)⁻¹ 1 0 := by
    rw [conjScale_inv_apply_one_zero]
    obtain ⟨t, ht⟩ := hγ
    rw [ht, mul_assoc, Int.mul_ediv_cancel_left _ he0]
    exact (dvd_neg).mpr (dvd_mul_right _ _)
  have h2' : HasSum
      (fun n : ℕ ↦ (chiD hD₂ ((γ 0 0 : ℤ) : ZMod D₂.natAbs) *
          oddCoeff hD hD₂ hDo
            (conjN e he
              (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod Do.natAbs)) γ⁻¹)) n) *
        Function.Periodic.qParam (D.natAbs : ℝ) (z : ℂ) ^ (e * n))
      (((⇑(thetaK hD) : ℍ → ℂ) ∣[(1 : ℤ)] conjScale e hN) (TauCeti.scaleGL e • z)) := by
    refine h2.congr_fun fun n ↦ ?_
    rw [thetaKCoeff_map_eq_oddCoeff h (conjScale e hN)⁻¹ ha' n, conjScale_inv_apply_one_one,
      map_conjScale_inv he hN, qParam_scaleGL_eq_pow, ← pow_mul]
  have hs1 := summable_norm_iff.mpr h1'.summable
  have hs2 := summable_norm_iff.mpr h2'.summable
  have hmul := hasSum_mul_scale_pow e _ _ _ hs1 hs2 h1' h2'
  rw [← thetaKProd_slash_eq_conjScale e hD hN z] at hmul
  refine hmul.congr_fun fun k ↦ ?_
  rw [oddProdCoeff]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  linear_combination
    (-(oddCoeff hD hD₂ hDo
        (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod Do.natAbs)) γ⁻¹) (k - e * j) *
      oddCoeff hD hD₂ hDo
        (conjN e he
          (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod Do.natAbs)) γ⁻¹)) j)) * hεε

/-- The coefficients of the trace to `Γ₀(L)`, `L = e|D₂|`, of a form `T = C·Θ_K(z)Θ_K(e z)` of
level `Γ₀(L|D_o|)`, as sums of the averages `oddAvg`. -/
theorem qExpansion_traceMF_coeff_eq_sum_oddAvg (h : OddSplit hD hD₂ hDo) (e : ℕ) [NeZero e]
    (he : Nat.Coprime e Do.natAbs) {L : ℕ} [NeZero L] (hL : L = e * D₂.natAbs)
    (hLb : Nat.Coprime L Do.natAbs)
    (T : ModularForm ((Gamma0 (L * Do.natAbs)).map (mapGL ℝ)) 2) (C : ℂ)
    (hT : ∀ z : ℍ, T z = C * thetaKProd e hD z) (m : ℕ) :
    (qExpansion 1 (traceMF L (L * Do.natAbs) (dvd_mul_right L Do.natAbs) T)).coeff m =
      C * ∑ n₂ ∈ Finset.range (m * D.natAbs / e + 1),
        oddAvg hD hD₂ hDo e he (m * D.natAbs - e * n₂) n₂ := by
  have hcoe : (⇑T : ℍ → ℂ) = C • ⇑(thetaKProd e hD) :=
    funext fun z ↦ by rw [hT, Pi.smul_apply, smul_eq_mul]
  rw [qExpansion_one_coeff_of_hasSum_width D.natAbs _
    (fun k ↦ C * (((Do.natAbs : ℂ) * (Nat.totient Do.natAbs : ℂ))⁻¹ *
      ∑ A : SL(2, ZMod Do.natAbs), oddProdCoeff hD hD₂ hDo e he A k)) ?_ m]
  · congr 1
    simp only [oddProdCoeff, oddAvg]
    rw [Finset.sum_comm, Finset.mul_sum]
  · intro z
    rw [traceMF_apply_eq_avg hLb T z]
    have hhasA : ∀ A : SL(2, ZMod Do.natAbs), HasSum
        (fun k : ℕ ↦ C * oddProdCoeff hD hD₂ hDo e he A⁻¹ k *
          Function.Periodic.qParam (D.natAbs : ℝ) (z : ℂ) ^ k)
        (((⇑T : ℍ → ℂ) ∣[(2 : ℤ)]
          (Classical.choose (gamma0ModHom_surjective hLb A⁻¹)).1⁻¹) z) := by
      intro A
      have hγ : gamma0ModHom L Do.natAbs (Classical.choose (gamma0ModHom_surjective hLb A⁻¹)) =
          A⁻¹ := Classical.choose_spec (gamma0ModHom_surjective hLb A⁻¹)
      have hdvd : ((e : ℤ) * (D₂.natAbs : ℤ)) ∣
          (Classical.choose (gamma0ModHom_surjective hLb A⁻¹)).1⁻¹ 1 0 := by
        have hmem := inv_mem (Classical.choose (gamma0ModHom_surjective hLb A⁻¹)).2
        rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hmem
        have hLc : ((e : ℤ) * (D₂.natAbs : ℤ)) = (L : ℤ) := by rw [hL]; push_cast; ring
        rw [hLc]
        exact hmem
      have hts := thetaKProd_slash_hasSum_odd h e he hdvd z
      rw [inv_inv] at hts
      have hmod : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod Do.natAbs))
          (Classical.choose (gamma0ModHom_surjective hLb A⁻¹)).1 = A⁻¹ := hγ
      rw [hmod] at hts
      rw [hcoe, ModularForm.SL_smul_slash, Pi.smul_apply, smul_eq_mul]
      exact (hts.mul_left C).congr_fun fun k ↦ mul_assoc _ _ _
    have h0 := (hasSum_sum (s := (Finset.univ : Finset (SL(2, ZMod Do.natAbs)))) fun A _ ↦
      hhasA A).mul_left ((Do.natAbs : ℂ) * (Nat.totient Do.natAbs : ℂ))⁻¹
    refine h0.congr_fun fun k ↦ ?_
    rw [← Fintype.sum_equiv (Equiv.inv (SL(2, ZMod Do.natAbs)))
      (fun A ↦ oddProdCoeff hD hD₂ hDo e he A⁻¹ k) (fun A ↦ oddProdCoeff hD hD₂ hDo e he A k)
      (fun _ ↦ rfl)]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    ring

omit [NeZero D₂.natAbs] [NeZero Do.natAbs] in
theorem thetaHat_zero (hD : Int.IsFundamentalDiscr D) : thetaHat hD 0 = thetaKConstTerm hD := by
  rw [thetaHat, if_pos rfl]

omit [NeZero D₂.natAbs] [NeZero Do.natAbs] in
theorem thetaHat_mul_natAbs (hD : Int.IsFundamentalDiscr D) {t : ℕ} (ht : t ≠ 0) :
    thetaHat hD (t * D.natAbs) = rK hD t := by
  rw [thetaHat, if_neg (mul_ne_zero ht (NeZero.ne _)), if_pos (dvd_mul_left _ _),
    Nat.mul_div_cancel _ (NeZero.pos _)]

/-- **The evaluation of the sums of averages**: formula (F). -/
theorem sum_oddAvg_eq_oddTraceRHS (h : OddSplit hD hD₂ hDo) (e : ℕ) [NeZero e]
    (he : Nat.Coprime e Do.natAbs) (m : ℕ) :
    ∑ n₂ ∈ Finset.range (m * D.natAbs / e + 1),
        oddAvg hD hD₂ hDo e he (m * D.natAbs - e * n₂) n₂ =
      oddTraceRHS e hD hDo (fun k ↦ chiD hD₂ (k : ZMod D₂.natAbs)) m := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [zero_mul, Nat.zero_div, zero_add, Finset.range_one, Finset.sum_singleton, mul_zero,
      Nat.sub_zero, oddAvg_of_eq_zero h e he (Or.inl rfl), thetaHat_zero, oddTraceRHS,
      if_pos rfl, sq]
  · have ha0 : 0 < D₂.natAbs := NeZero.pos _
    have hb0 : 0 < Do.natAbs := NeZero.pos _
    have he0 : 0 < e := NeZero.pos e
    have hm0 : 0 < m := Nat.pos_of_ne_zero hm
    obtain ⟨K, hKdef⟩ : ∃ K, K = m * D.natAbs := ⟨_, rfl⟩
    obtain ⟨M, hMdef⟩ : ∃ M, M = m * Do.natAbs := ⟨_, rfl⟩
    have hK : K = D₂.natAbs * M := by rw [hKdef, hMdef, h.natAbs_eq]; ring
    have hM0 : 0 < M := by rw [hMdef]; exact Nat.mul_pos hm0 hb0
    have hK0 : 0 < K := by rw [hK]; exact Nat.mul_pos ha0 hM0
    have hsub : ∀ s : ℕ, K - e * (D₂.natAbs * s) = D₂.natAbs * (M - e * s) := by
      intro s
      rw [hK, Nat.mul_sub]
      congr 1
      ring
    have hes_of : ∀ s : ℕ, e * (D₂.natAbs * s) < K → e * s < M := by
      intro s hlt
      have : D₂.natAbs * (e * s) < D₂.natAbs * M := by
        rw [← hK]
        calc D₂.natAbs * (e * s) = e * (D₂.natAbs * s) := by ring
          _ < K := hlt
      exact Nat.lt_of_mul_lt_mul_left this
    rw [← hKdef]
    have hterm : ∀ n₂ ∈ Finset.range (K / e + 1),
        oddAvg hD hD₂ hDo e he (K - e * n₂) n₂ =
          (if n₂ = 0 then thetaKConstTerm hD * rK hD m else 0) +
          (if n₂ ≠ 0 ∧ e * n₂ = K then thetaKConstTerm hD * thetaHat hD n₂ else 0) +
          (if n₂ ≠ 0 ∧ e * n₂ < K ∧ D₂.natAbs ∣ n₂ then
            genusTermTw e hDo (fun k ↦ chiD hD₂ (k : ZMod D₂.natAbs))
              ((K - e * n₂) / D₂.natAbs) (n₂ / D₂.natAbs) else 0) := by
      intro n₂ hn₂
      have hle : e * n₂ ≤ K := by
        rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le he0] at hn₂
        rwa [mul_comm]
      rcases eq_or_ne n₂ 0 with rfl | h0
      · rw [mul_zero, Nat.sub_zero, oddAvg_of_eq_zero h e he (Or.inr rfl), thetaHat_zero, hKdef,
          thetaHat_mul_natAbs hD hm, if_pos rfl, if_neg (fun hc ↦ hc.1 rfl),
          if_neg (fun hc ↦ hc.1 rfl), add_zero, add_zero, mul_comm]
      · rw [if_neg h0]
        rcases hle.eq_or_lt with heq | hlt
        · have hsub0 : K - e * n₂ = 0 := by omega
          rw [hsub0, oddAvg_of_eq_zero h e he (Or.inl rfl), thetaHat_zero, if_pos ⟨h0, heq⟩,
            if_neg (fun hc ↦ absurd hc.2.1 (by omega)), zero_add, add_zero]
        · have hsub0 : K - e * n₂ ≠ 0 := by omega
          rw [if_neg (fun hc ↦ absurd hc.2 (by omega))]
          by_cases hd : D₂.natAbs ∣ n₂
          · obtain ⟨s, rfl⟩ := hd
            have hs0 : s ≠ 0 := fun hs ↦ h0 (by rw [hs, mul_zero])
            have hes := hes_of s hlt
            rw [if_pos ⟨h0, hlt, dvd_mul_right _ _⟩, hsub s, Nat.mul_div_cancel_left _ ha0,
              Nat.mul_div_cancel_left _ ha0,
              oddAvg_mul_mul_eq_genusTermTw h e he (by omega) hs0 (m := m)
                (by rw [← hMdef]; omega), zero_add, zero_add]
          · rw [if_neg (fun hc ↦ hd hc.2.2), oddAvg_of_ne_zero h e he hsub0 h0,
              if_neg (fun hc ↦ hd hc.2), add_zero, add_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hS0 : ∑ n₂ ∈ Finset.range (K / e + 1),
        (if n₂ = 0 then thetaKConstTerm hD * rK hD m else 0) =
        thetaKConstTerm hD * rK hD m := by
      rw [Finset.sum_ite_eq' (Finset.range (K / e + 1)) 0
        (fun _ ↦ thetaKConstTerm hD * rK hD m), if_pos (Finset.mem_range.mpr (Nat.succ_pos _))]
    have hS1 : ∑ n₂ ∈ Finset.range (K / e + 1),
        (if n₂ ≠ 0 ∧ e * n₂ = K then thetaKConstTerm hD * thetaHat hD n₂ else 0) =
        if e ∣ m then thetaKConstTerm hD * rK hD (m / e) else 0 := by
      by_cases hem : e ∣ m
      · rw [if_pos hem]
        obtain ⟨t, ht⟩ := hem
        have ht0 : t ≠ 0 := fun h0 ↦ hm (by rw [ht, h0, mul_zero])
        have hKt : e * (t * D.natAbs) = K := by rw [hKdef, ht]; ring
        rw [Finset.sum_eq_single (t * D.natAbs)]
        · rw [if_pos ⟨mul_ne_zero ht0 (NeZero.ne _), hKt⟩, thetaHat_mul_natAbs hD ht0, ht,
            Nat.mul_div_cancel_left _ he0]
        · intro n₂ _ hne
          rw [if_neg]
          rintro ⟨-, heq⟩
          exact hne (Nat.eq_of_mul_eq_mul_left he0 (heq.trans hKt.symm))
        · intro hnot
          exfalso
          apply hnot
          rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le he0, mul_comm, hKt]
      · rw [if_neg hem]
        refine Finset.sum_eq_zero fun n₂ _ ↦ ?_
        split_ifs with hc
        · obtain ⟨h0, heq⟩ := hc
          have hth : thetaHat hD n₂ = 0 := by
            rw [thetaHat, if_neg h0, if_neg]
            rintro ⟨s, rfl⟩
            apply hem
            refine ⟨s, ?_⟩
            have : (e * s) * D.natAbs = m * D.natAbs := by rw [← hKdef, ← heq]; ring
            exact (Nat.eq_of_mul_eq_mul_right (NeZero.pos _) this).symm
          rw [hth, mul_zero]
        · rfl
    have hS2 : ∑ n₂ ∈ Finset.range (K / e + 1),
        (if n₂ ≠ 0 ∧ e * n₂ < K ∧ D₂.natAbs ∣ n₂ then
          genusTermTw e hDo (fun k ↦ chiD hD₂ (k : ZMod D₂.natAbs))
            ((K - e * n₂) / D₂.natAbs) (n₂ / D₂.natAbs) else 0) =
        genusInteriorTw e hDo (fun k ↦ chiD hD₂ (k : ZMod D₂.natAbs)) M := by
      rw [genusInteriorTw, ← Finset.sum_filter]
      refine Finset.sum_nbij' (fun n₂ ↦ (K - e * n₂) / D₂.natAbs)
        (fun n₁ ↦ D₂.natAbs * ((M - n₁) / e)) ?_ ?_ ?_ ?_ ?_
      · intro n₂ hn₂
        obtain ⟨-, h0, hlt, ⟨s, rfl⟩⟩ := Finset.mem_filter.mp hn₂
        have hs0 : 0 < s := Nat.pos_of_ne_zero fun hs ↦ h0 (by rw [hs, mul_zero])
        have hes := hes_of s hlt
        have h1 : 0 < e * s := Nat.mul_pos he0 hs0
        rw [hsub s, Nat.mul_div_cancel_left _ ha0, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [Nat.sub_sub_self hes.le]
        exact dvd_mul_right _ _
      · intro n₁ hn₁
        obtain ⟨hIcc, ⟨t, ht⟩⟩ := Finset.mem_filter.mp hn₁
        rw [Finset.mem_Icc] at hIcc
        have ht0 : t ≠ 0 := by
          rintro rfl
          omega
        rw [ht, Nat.mul_div_cancel_left _ he0]
        have hKt : e * (D₂.natAbs * t) = D₂.natAbs * (M - n₁) := by rw [ht]; ring
        have hlt : D₂.natAbs * (M - n₁) < D₂.natAbs * M :=
          Nat.mul_lt_mul_of_pos_left (by omega) ha0
        rw [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le he0]
        refine ⟨?_, mul_ne_zero ha0.ne' ht0, ?_, dvd_mul_right _ _⟩
        · rw [mul_comm, hKt, hK]
          exact hlt.le
        · rw [hKt, hK]
          exact hlt
      · intro n₂ hn₂
        obtain ⟨-, h0, hlt, ⟨s, rfl⟩⟩ := Finset.mem_filter.mp hn₂
        have hes := hes_of s hlt
        rw [hsub s, Nat.mul_div_cancel_left _ ha0, Nat.sub_sub_self hes.le,
          Nat.mul_div_cancel_left _ he0]
      · intro n₁ hn₁
        obtain ⟨hIcc, ⟨t, ht⟩⟩ := Finset.mem_filter.mp hn₁
        rw [Finset.mem_Icc] at hIcc
        rw [ht, Nat.mul_div_cancel_left _ he0, hsub t, Nat.mul_div_cancel_left _ ha0, ← ht]
        omega
      · intro n₂ hn₂
        obtain ⟨-, h0, hlt, ⟨s, rfl⟩⟩ := Finset.mem_filter.mp hn₂
        have hes := hes_of s hlt
        rw [hsub s, Nat.mul_div_cancel_left _ ha0, Nat.mul_div_cancel_left _ ha0,
          Nat.sub_sub_self hes.le, Nat.mul_div_cancel_left _ he0]
    rw [hS0, hS1, hS2, oddTraceRHS, if_neg hm, hMdef]

/-- **The trace over the odd part of the level** (piece (A) of the proof of Tunnell's formula
for the classes `n ≡ 1 (mod 8)` and `n = 2m`). For `D = D₂·D_o` (`OddSplit`), `e` prime to
`D_o`, `L = e|D₂|` and a form `T` of level `Γ₀(L|D_o|)` with `T(z) = C·Θ_K(z)·Θ_K(e z)`, the
trace of `T` to `Γ₀(L)` has the Fourier coefficients `C·(F)`. -/
theorem qExpansion_traceMF_odd_coeff (h : OddSplit hD hD₂ hDo) (e : ℕ) [NeZero e]
    (he : Nat.Coprime e Do.natAbs) {L : ℕ} [NeZero L] (hL : L = e * D₂.natAbs)
    (hLb : Nat.Coprime L Do.natAbs)
    (T : ModularForm ((Gamma0 (L * Do.natAbs)).map (mapGL ℝ)) 2) (C : ℂ)
    (hT : ∀ z : ℍ, T z = C * thetaKProd e hD z) (m : ℕ) :
    (qExpansion 1 (traceMF L (L * Do.natAbs) (dvd_mul_right L Do.natAbs) T)).coeff m =
      C * oddTraceRHS e hD hDo (fun k ↦ chiD hD₂ (k : ZMod D₂.natAbs)) m := by
  rw [qExpansion_traceMF_coeff_eq_sum_oddAvg h e he hL hLb T C hT m,
    sum_oddAvg_eq_oddTraceRHS h e he m]

end TauTrack.GrossZagier.TunnellClasses
