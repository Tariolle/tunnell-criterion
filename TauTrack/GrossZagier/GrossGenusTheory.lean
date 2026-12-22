
import TauTrack.GrossZagier.QuadFieldConj
import TauTrack.GrossZagier.GrossTraceLocal


/-!
This module consolidates all level-independent genus-theory machinery shared between the
Gross–Zagier height-pairing proofs at levels `N = 11` and `N = 37` (and arbitrary coprime levels
`N`):

1. **Prime-discriminant properties**: `dvd_of_mem_primeDiscrsOf`, `primeDiscrsOf_basic_props`,
   `primeDiscrsOf_props`, `odd_primeDiscr_natAbs`, `odd_prime_sq_ndvd_disc`,
   `even_primeDiscr_cases`, `even_primeDiscrs_sdiff_mod4`, `chiD_sq_eq_one_of_coprime`.
2. **Genus characters on `Cl(K)` and ramified primes**: `genusChar_mk0_eq_chiD`,
   `ramifiedPrimeOfDvd`, `coprime_rep_of_classGroup`, `idealClassCount_inv_pos_of_mk0`.
3. **2-adic Hensel lifting and even-genus mod-64 congruence**: `hensel_sq_add_of_dvd_eight`,
   `hensel_sq_add_fifteen`, `hensel_sq_add_39`, `even_genus_dvd64_congr`,
   `chiD_neg_eq_one_of_even_genus_congr`, `even_genus_chiD_neg_eq_one_of_norm_dvd`.
4. **Principal genus, class-pair rewriting of `grossTraceInterior`, and 2-torsion count**:
   `monoidHom_prod_apply`, `isSquare_iff_forall_genusChar_eq_one`,
   `grossTraceInterior_eq_sum_classPairs`, `card_clK_two_torsion`,
   `two_mul_card_twoTorsion_eq_two_pow`.
-/

namespace TauTrack.GrossZagier.GrossGenusTheory

open NumberField IsDedekindDomain
open TauTrack.GrossZagier.QuadFieldConj
open scoped NumberField

/-! ## Section 1: Prime-discriminant properties and quadratic character values -/

section PrimeDiscrProps

lemma dvd_of_mem_primeDiscrsOf {D : ℤ} (hD_fund : Int.IsFundamentalDiscr D)
    {P : ℤ} (hP : P ∈ GrossGenus.primeDiscrsOf hD_fund) : P ∣ D := by
  rw [← GrossGenus.primeDiscrsOf_prod hD_fund]
  exact Finset.dvd_prod_of_mem _ hP

lemma chiD_sq_eq_one_of_coprime {D : ℤ} [NeZero D.natAbs]
    (hD : Int.IsFundamentalDiscr D) {a : ℤ} (hcop : Nat.Coprime a.natAbs D.natAbs) :
    (TauTrack.S75.TwistFricke.chiD hD a) ^ 2 = 1 := by
  have h1 : TauTrack.S75.TwistFricke.chiD hD a =
      (TauCeti.Multiquadratic.fundamentalDiscriminantChar D hD a : ℂ) := by
    rw [TauTrack.S75.TwistFricke.chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply]
  rw [h1]
  have hu : IsUnit (a : ZMod D.natAbs) := by
    rw [← ZMod.natCast_zmod_val (a : ZMod D.natAbs), ZMod.isUnit_iff_coprime]
    have hcop_z : IsCoprime a (D.natAbs : ℤ) := Int.isCoprime_iff_nat_coprime.mpr hcop
    have hval : Nat.Coprime (a : ZMod D.natAbs).val D.natAbs := by
      have hmod : ((a : ZMod D.natAbs).val : ℤ) ≡ a [ZMOD (D.natAbs : ℤ)] := by
        rw [← ZMod.intCast_eq_intCast_iff]; simp
      have hcop' : IsCoprime ((a : ZMod D.natAbs).val : ℤ) (D.natAbs : ℤ) := by
        obtain ⟨k, hk⟩ := hmod.symm.dvd
        obtain ⟨u, v, huv⟩ := hcop_z
        refine ⟨u, v - u * k, ?_⟩
        linear_combination huv + u * hk
      simpa [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Int.natAbs_abs] using hcop'
    exact hval
  obtain ⟨u, hu_eq⟩ := hu
  have hunit : IsUnit (TauCeti.Multiquadratic.fundamentalDiscriminantChar D hD (u : ZMod D.natAbs)) :=
    u.isUnit.map (TauCeti.Multiquadratic.fundamentalDiscriminantChar D hD).toMonoidHom
  rcases Int.isUnit_iff.mp hunit with hval | hval
  · rw [← hu_eq, hval]; norm_num
  · rw [← hu_eq, hval]; norm_num

lemma odd_primeDiscr_natAbs {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D)
    {P : ℤ} (hP : P ∈ GrossGenus.primeDiscrsOf hD_fund)
    (hp2 : GrossTraceLocal.primeOfPrimeDiscr P ≠ 2) :
    P.natAbs = GrossTraceLocal.primeOfPrimeDiscr P := by
  have hP_pd := GrossGenus.isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP
  have hp_prime := GrossTraceLocal.primeOfPrimeDiscr_prime hP_pd
  obtain ⟨kP, hkP1, hkP_eq⟩ := GrossTraceLocal.exists_pow_eq_natAbs_of_isPrimeDiscriminant hP_pd
  rcases TauCeti.Multiquadratic.isPrimeDiscriminant_iff.mp hP_pd with hev | ⟨q, hq, _, rfl⟩
  · exfalso
    have h2P : 2 ∣ P.natAbs := by
      rcases TauCeti.Multiquadratic.isEvenPrimeDiscriminant_iff.mp hev with rfl | rfl | rfl <;> decide
    rw [hkP_eq] at h2P
    exact hp2 (((Nat.dvd_prime hp_prime).mp (Nat.prime_two.dvd_of_dvd_pow h2P)).resolve_left
      (by decide) |>.symm)
  · have hqabs : (TauCeti.Multiquadratic.oddPrimeDiscriminant q).natAbs = q :=
      TauCeti.Multiquadratic.oddPrimeDiscriminant_natAbs q
    rw [hqabs] at hkP_eq ⊢
    have hdvd : GrossTraceLocal.primeOfPrimeDiscr (TauCeti.Multiquadratic.oddPrimeDiscriminant q) ∣ q := by
      conv_rhs => rw [hkP_eq]
      exact dvd_pow_self _ (by omega)
    exact ((Nat.dvd_prime hq).mp hdvd |>.resolve_left hp_prime.ne_one).symm

lemma odd_prime_sq_ndvd_disc {D : ℤ} (hD_fund : Int.IsFundamentalDiscr D)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ (p * p ∣ D.natAbs) := by
  intro hp2D
  rcases Int.isFundamentalDiscr_iff_squarefree.mp hD_fund with ⟨_, hsf⟩ | ⟨hmod, hsf, _⟩
  · have hsfN : Squarefree D.natAbs := Int.squarefree_natAbs.mpr hsf
    exact hp.ne_one (Nat.isUnit_iff.mp (hsfN p hp2D))
  · have hsfN : Squarefree (D / 4).natAbs := Int.squarefree_natAbs.mpr hsf
    have h4D : 4 ∣ D.natAbs := Int.natCast_dvd.mp (Int.dvd_of_emod_eq_zero hmod)
    have hcop : Nat.Coprime (p * p) 4 :=
      (Nat.Coprime.mul_left ((Nat.coprime_primes hp Nat.prime_two).mpr hp2)
        ((Nat.coprime_primes hp Nat.prime_two).mpr hp2)).pow_right 2
    have hdiv : (D / 4).natAbs = D.natAbs / 4 := by omega
    rw [hdiv] at hsfN
    obtain ⟨k, hk⟩ := h4D
    have hp2_4 : p * p ∣ D.natAbs / 4 := by
      rw [hk, Nat.mul_div_cancel_left k (by decide : 0 < 4)]
      exact hcop.dvd_of_dvd_mul_left (hk ▸ hp2D)
    exact hp.ne_one (Nat.isUnit_iff.mp (hsfN p hp2_4))

end PrimeDiscrProps

/-! ## Section 2: Genus characters on `Cl(K)`, ramified primes, and coprime representatives -/

section GenusCharAndRamified

set_option maxHeartbeats 800000 in
lemma genusChar_mk0_eq_chiD {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    {P : ℤ} (hP : P ∈ GrossGenus.primeDiscrsOf hD_fund)
    (I : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))))
    (hcop : Nat.Coprime (Ideal.absNorm I.1) (GrossTraceLocal.primeOfPrimeDiscr P)) :
    let hP_fund := (GrossGenus.isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP).isFundamentalDiscr
    letI : NeZero P.natAbs := GrossGenus.neZero_natAbs_of_isFundamentalDiscr hP_fund
    (GrossGenus.genusCharClassGroup hD_neg hD_fund
      (Finset.singleton_subset_iff.mpr hP) (ClassGroup.mk0 I) : ℂ) =
      TauTrack.S75.TwistFricke.chiD hP_fund (Ideal.absNorm I.1) := by
  intro hP_fund
  let : NeZero P.natAbs := GrossGenus.neZero_natAbs_of_isFundamentalDiscr hP_fund
  have hP_pd := GrossGenus.isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP
  have hp_prime : (GrossTraceLocal.primeOfPrimeDiscr P).Prime :=
    GrossTraceLocal.primeOfPrimeDiscr_prime hP_pd
  obtain ⟨kP, hkP1, hkP_eq⟩ := GrossTraceLocal.exists_pow_eq_natAbs_of_isPrimeDiscriminant hP_pd
  have hcop_P_iff : ∀ m : ℕ,
      Nat.Coprime m P.natAbs ↔ Nat.Coprime m (GrossTraceLocal.primeOfPrimeDiscr P) := fun m ↦ by
    rw [hkP_eq]
    exact ⟨fun h ↦ h.coprime_dvd_right (dvd_pow_self _ (by omega)), fun h ↦ h.pow_right kP⟩
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  let χP : ClassGroup (𝓞 K) →* ℤˣ :=
    GrossGenus.genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP)
  suffices h : ∀ (J : Ideal (𝓞 K)) (hJ : J ≠ ⊥),
      Nat.Coprime (Ideal.absNorm J) (GrossTraceLocal.primeOfPrimeDiscr P) →
      (χP (ClassGroup.mk0 ⟨J, mem_nonZeroDivisors_of_ne_zero hJ⟩) : ℂ) =
        TauTrack.S75.TwistFricke.chiD hP_fund (Ideal.absNorm J) by
    exact h I.1 (nonZeroDivisors.ne_zero I.2) hcop
  intro J hJ hJ_cop
  classical
  refine UniqueFactorizationMonoid.induction_on_prime (α := Ideal (𝓞 K)) J
    (fun h ↦ absurd Submodule.zero_eq_bot h) ?_ ?_ hJ hJ_cop
  · intro u hu _ _
    have hu_top : u = ⊤ := Ideal.isUnit_iff.mp hu
    subst hu_top
    have hmk : ClassGroup.mk0 (⟨⊤, mem_nonZeroDivisors_of_ne_zero top_ne_bot⟩ :
        nonZeroDivisors (Ideal (𝓞 K))) = 1 := by
      rw [ClassGroup.mk0_eq_one_iff]; exact ⟨1, by simp⟩
    rw [hmk, map_one, Ideal.absNorm_top]; simp
  · intro a 𝔮 ha h𝔮 ih _ hqa_cop
    have h𝔮_ne : 𝔮 ≠ ⊥ := h𝔮.ne_zero
    have h𝔮_prime : 𝔮.IsPrime := Ideal.isPrime_of_prime h𝔮
    rw [map_mul] at hqa_cop ⊢
    have h𝔮_cop : Nat.Coprime (Ideal.absNorm 𝔮) (GrossTraceLocal.primeOfPrimeDiscr P) :=
      (Nat.coprime_mul_iff_left.mp hqa_cop).1
    have ha_cop : Nat.Coprime (Ideal.absNorm a) (GrossTraceLocal.primeOfPrimeDiscr P) :=
      (Nat.coprime_mul_iff_left.mp hqa_cop).2
    have hmk_mul : ClassGroup.mk0 (⟨𝔮 * a, mem_nonZeroDivisors_of_ne_zero (mul_ne_zero h𝔮_ne ha)⟩ :
        nonZeroDivisors (Ideal (𝓞 K))) =
        ClassGroup.mk0 ⟨𝔮, mem_nonZeroDivisors_of_ne_zero h𝔮_ne⟩ *
        ClassGroup.mk0 ⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩ := by
      rw [← map_mul]; rfl
    rw [hmk_mul, map_mul, Units.val_mul, Int.cast_mul, Nat.cast_mul, map_mul, ih ha ha_cop]
    congr 1
    have h𝔮_max : 𝔮.IsMaximal := h𝔮_prime.isMaximal h𝔮_ne
    have hN_gt1 : 1 < Ideal.absNorm 𝔮 := by
      by_contra hle; exact h𝔮_max.ne_top (Ideal.absNorm_eq_one_iff.mp (by
        have := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔮_ne); omega))
    have hex : ∃ k : ℕ, 1 < k ∧ (k : 𝓞 K) ∈ 𝔮 := ⟨Ideal.absNorm 𝔮, hN_gt1, Ideal.absNorm_mem 𝔮⟩
    let q := Nat.find hex
    have hq_spec := Nat.find_spec hex
    have hq_prime : q.Prime := by
      rw [Nat.prime_def_lt']
      refine ⟨hq_spec.1, fun d hd1 hd_lt hdvd ↦ ?_⟩
      obtain ⟨m, hm⟩ := hdvd
      have hmul : (d : 𝓞 K) * (m : 𝓞 K) ∈ 𝔮 := by
        have : (q : 𝓞 K) = (d : 𝓞 K) * (m : 𝓞 K) := by exact_mod_cast hm
        rw [← this]; exact hq_spec.2
      rcases h𝔮_prime.mem_or_mem hmul with h | h
      · exact Nat.find_min hex hd_lt ⟨hd1, h⟩
      · have hm1 : 1 < m := by nlinarith
        have hm_lt : m < q := by nlinarith
        exact Nat.find_min hex hm_lt ⟨hm1, h⟩
    have hnorm_q : Ideal.absNorm (Ideal.span {(q : 𝓞 K)}) = q ^ 2 := by
      rw [Ideal.absNorm_span_singleton]
      have hpeq : (q : 𝓞 K) = algebraMap ℤ (𝓞 K) (q : ℤ) := by norm_cast
      rw [hpeq, Algebra.norm_algebraMap]
      have hfin : Module.finrank ℤ (𝓞 K) = 2 := by
        have := NumberField.RingOfIntegers.rank K
        rw [QuadraticAlgebra.finrank_eq_two] at this; exact_mod_cast this
      rw [hfin]; simp
    obtain ⟨𝔮', h𝔮'⟩ := Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq_spec.2))
    have hprod_norm : Ideal.absNorm 𝔮 * Ideal.absNorm 𝔮' = q ^ 2 := by
      have := congrArg Ideal.absNorm h𝔮'; rw [map_mul, hnorm_q] at this; exact this.symm
    rcases (Nat.dvd_prime_pow hq_prime).mp ⟨Ideal.absNorm 𝔮', hprod_norm.symm⟩ with ⟨k, hk_le, hk_eq⟩
    have hk_ne0 : k ≠ 0 := by intro h0; rw [h0, pow_zero] at hk_eq; omega
    rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
    · rw [pow_one] at hk_eq
      have h𝔮'_norm : Ideal.absNorm 𝔮' = q := by rw [hk_eq] at hprod_norm; nlinarith [hq_prime.two_le]
      have h𝔮'_ne : 𝔮' ≠ ⊥ := by
        intro hb; rw [hb, Ideal.absNorm_bot] at h𝔮'_norm; exact hq_prime.ne_zero h𝔮'_norm.symm
      have hqp_ne : q ≠ GrossTraceLocal.primeOfPrimeDiscr P := by
        intro heq; rw [hk_eq, heq, Nat.coprime_self] at h𝔮_cop
        exact hp_prime.ne_one h𝔮_cop
      have hq_cop_P : Nat.Coprime q P.natAbs :=
        (hcop_P_iff q).mpr ((Nat.coprime_primes hq_prime hp_prime).mpr hqp_ne)
      have hfiber_q : ∀ L : nonZeroDivisors (Ideal (𝓞 K)), Ideal.absNorm L.1 = q →
          L.1 = 𝔮 ∨ L.1 = 𝔮' := by
        intro L hLq
        have hL_ne : L.1 ≠ ⊥ := by
          intro hb; rw [hb, Ideal.absNorm_bot] at hLq; exact hq_prime.ne_zero hLq.symm
        have hq_mem : (q : 𝓞 K) ∈ L.1 := by rw [← hLq]; exact Ideal.absNorm_mem L.1
        have hdvd : L.1 ∣ 𝔮 * 𝔮' := by
          rw [← h𝔮']; exact Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq_mem))
        have hL_ne_top : L.1 ≠ ⊤ := by
          intro ht; rw [ht, Ideal.absNorm_top] at hLq; exact hq_prime.ne_one hLq.symm
        have hL_prime : L.1.IsPrime := by
          refine Ideal.IsMaximal.isPrime ⟨⟨hL_ne_top, fun M hLM ↦ ?_⟩⟩
          obtain ⟨N, hN⟩ := Ideal.dvd_iff_le.mpr hLM.le
          have hm := congrArg Ideal.absNorm hN; rw [map_mul, hLq] at hm
          rcases (Nat.dvd_prime hq_prime).mp ⟨Ideal.absNorm N, hm⟩ with h1 | h2
          · exact Ideal.absNorm_eq_one_iff.mp h1
          · exfalso; have hN1 : Ideal.absNorm N = 1 := by rw [h2] at hm; nlinarith [hq_prime.two_le]
            rw [Ideal.absNorm_eq_one_iff.mp hN1, Ideal.mul_top] at hN; exact hLM.ne hN
        rw [Ideal.dvd_iff_le] at hdvd
        rcases hL_prime.mul_le.mp hdvd with hle | hle
        · left; exact ((h𝔮_prime.isMaximal h𝔮_ne).eq_of_le hL_prime.ne_top hle).symm
        · have h𝔮'_ne_top : 𝔮' ≠ ⊤ := by
            intro ht; rw [ht, Ideal.absNorm_top] at h𝔮'_norm; exact hq_prime.ne_one h𝔮'_norm.symm
          have h𝔮'_prime : 𝔮'.IsPrime := by
            refine Ideal.IsMaximal.isPrime ⟨⟨h𝔮'_ne_top, fun M hM ↦ ?_⟩⟩
            obtain ⟨N, hN⟩ := Ideal.dvd_iff_le.mpr hM.le
            have hm := congrArg Ideal.absNorm hN; rw [map_mul, h𝔮'_norm] at hm
            rcases (Nat.dvd_prime hq_prime).mp ⟨Ideal.absNorm N, hm⟩ with h1 | h2
            · exact Ideal.absNorm_eq_one_iff.mp h1
            · exfalso; have hN1 : Ideal.absNorm N = 1 := by rw [h2] at hm; nlinarith [hq_prime.two_le]
              rw [Ideal.absNorm_eq_one_iff.mp hN1, Ideal.mul_top] at hN; exact hM.ne hN
          right; exact ((h𝔮'_prime.isMaximal h𝔮'_ne).eq_of_le hL_prime.ne_top hle).symm
      let 𝔮₀ : nonZeroDivisors (Ideal (𝓞 K)) := ⟨𝔮, mem_nonZeroDivisors_of_ne_zero h𝔮_ne⟩
      let 𝔮'₀ : nonZeroDivisors (Ideal (𝓞 K)) := ⟨𝔮', mem_nonZeroDivisors_of_ne_zero h𝔮'_ne⟩
      have hχ_eq : χP (ClassGroup.mk0 𝔮'₀) = χP (ClassGroup.mk0 𝔮₀) := by
        have h1 : ClassGroup.mk0 𝔮₀ * ClassGroup.mk0 𝔮'₀ = 1 := by
          rw [← map_mul, ClassGroup.mk0_eq_one_iff]
          exact ⟨(q : 𝓞 K), h𝔮'.symm⟩
        have h2 : ClassGroup.mk0 𝔮'₀ = (ClassGroup.mk0 𝔮₀)⁻¹ := eq_inv_of_mul_eq_one_right h1
        rw [h2, map_inv]
        rcases Int.units_eq_one_or (χP (ClassGroup.mk0 𝔮₀)) with hv | hv <;> simp [hv]
      have hgen := GrossGenus.sum_genusChar_idealClassCount_eq_rGenus hD_neg hD_fund
        (Finset.singleton_subset_iff.mpr hP) q
      dsimp only at hgen
      have hlhs : ∑ A : ClassGroup (𝓞 K),
          (GrossGenus.genusCharClassGroup hD_neg hD_fund (Finset.singleton_subset_iff.mpr hP) A : ℂ) *
            (GrossGenus.idealClassCount (D := D) A q : ℂ) =
          ((Ideal.absNormFiber (𝓞 K) q).card : ℂ) * (χP (ClassGroup.mk0 𝔮₀) : ℂ) := by
        have hfib : ∀ A : ClassGroup (𝓞 K),
            (χP A : ℂ) * (GrossGenus.idealClassCount (D := D) A q : ℂ) =
              ∑ L ∈ (Ideal.absNormFiber (𝓞 K) q).filter (fun L ↦ ClassGroup.mk0 L = A),
                (χP (ClassGroup.mk0 L) : ℂ) := by
          intro A
          rw [GrossGenus.idealClassCount, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun L hL ↦ ?_
          rw [Finset.mem_filter] at hL; simp [hL.2]
        change ∑ A : ClassGroup (𝓞 K), (χP A : ℂ) * (GrossGenus.idealClassCount (D := D) A q : ℂ) = _
        simp_rw [hfib]
        have hfw : ∑ A : ClassGroup (𝓞 K),
            ∑ L ∈ (Ideal.absNormFiber (𝓞 K) q).filter (fun L ↦ ClassGroup.mk0 L = A),
              (χP (ClassGroup.mk0 L) : ℂ) =
            ∑ L ∈ Ideal.absNormFiber (𝓞 K) q, (χP (ClassGroup.mk0 L) : ℂ) :=
          Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
        rw [hfw]
        have hconst : ∀ L ∈ Ideal.absNormFiber (𝓞 K) q,
            (χP (ClassGroup.mk0 L) : ℂ) = (χP (ClassGroup.mk0 𝔮₀) : ℂ) := by
          intro L hL
          rcases hfiber_q L (Ideal.mem_absNormFiber.mp hL) with h1 | h1
          · have : L = 𝔮₀ := Subtype.ext h1; rw [this]
          · have : L = 𝔮'₀ := Subtype.ext h1; rw [this, hχ_eq]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      set D₁ := ∏ Q ∈ ({P} : Finset ℤ), Q
      set D₂ := ∏ Q ∈ GrossGenus.primeDiscrsOf hD_fund \ {P}, Q
      have h₁_fund := GrossGenus.isFundamentalDiscr_prod_subset hD_fund (Finset.singleton_subset_iff.mpr hP)
      have h₂_fund := GrossGenus.isFundamentalDiscr_prod_subset hD_fund
        (Finset.sdiff_subset (s := GrossGenus.primeDiscrsOf hD_fund) (t := {P}))
      let : NeZero D₁.natAbs := GrossGenus.neZero_natAbs_of_isFundamentalDiscr h₁_fund
      let : NeZero D₂.natAbs := GrossGenus.neZero_natAbs_of_isFundamentalDiscr h₂_fund
      have hP_prod : D₁ = P := Finset.prod_singleton _ _
      have hrG_q : GrossGenus.rGenus D₁ D₂ h₁_fund h₂_fund q =
          TauTrack.S75.TwistFricke.chiD hP_fund q + TauTrack.S75.TwistFricke.chiD h₂_fund q := by
        rw [GrossGenus.rGenus, hq_prime.divisors, Finset.sum_pair hq_prime.ne_one.symm]
        simp only [Nat.div_one, Nat.div_self hq_prime.pos, Nat.cast_one, map_one, one_mul, mul_one]
        have hcongr : TauTrack.S75.TwistFricke.chiD h₁_fund q = TauTrack.S75.TwistFricke.chiD hP_fund q := by
          have : ∀ (E₁ E₂ : ℤ) [NeZero E₁.natAbs] [NeZero E₂.natAbs]
              (h₁ : Int.IsFundamentalDiscr E₁) (h₂ : Int.IsFundamentalDiscr E₂) (_ : E₁ = E₂),
              TauTrack.S75.TwistFricke.chiD h₁ q = TauTrack.S75.TwistFricke.chiD h₂ q := by
            rintro E₁ E₂ _ _ h₁ h₂ rfl; rfl
          exact this _ _ _ _ hP_prod
        rw [hcongr, add_comm]
      have hgen' : ((Ideal.absNormFiber (𝓞 K) q).card : ℂ) * (χP (ClassGroup.mk0 𝔮₀) : ℂ) =
          TauTrack.S75.TwistFricke.chiD hP_fund q + TauTrack.S75.TwistFricke.chiD h₂_fund q := by
        rw [← hlhs, ← hrG_q]; exact hgen
      have hcard_rK : ((Ideal.absNormFiber (𝓞 K) q).card : ℂ) =
          1 + TauTrack.S75.TwistFricke.chiD hD_fund q := by
        have h1 := sum_idealClassCount_eq_rK hD_neg hD_fund hq_prime.pos
        have hsum_card : ∑ A : ClassGroup (𝓞 K), (GrossGenus.idealClassCount (D := D) A q : ℂ) =
            ((Ideal.absNormFiber (𝓞 K) q).card : ℂ) := by
          have hfib : ∀ A : ClassGroup (𝓞 K), (GrossGenus.idealClassCount (D := D) A q : ℂ) =
              ∑ _ ∈ (Ideal.absNormFiber (𝓞 K) q).filter (fun L ↦ ClassGroup.mk0 L = A), (1 : ℂ) := by
            intro A
            change (((Ideal.absNormFiber (𝓞 K) q).filter (fun L ↦ ClassGroup.mk0 L = A)).card : ℂ) = _
            rw [Finset.card_eq_sum_ones, Nat.cast_sum]
            simp only [Nat.cast_one]
          simp_rw [hfib]
          have hfw : ∑ A : ClassGroup (𝓞 K),
              ∑ _ ∈ (Ideal.absNormFiber (𝓞 K) q).filter (fun L ↦ ClassGroup.mk0 L = A), (1 : ℂ) =
              ∑ _ ∈ Ideal.absNormFiber (𝓞 K) q, (1 : ℂ) :=
            Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
          rw [hfw, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hsum_card] at h1
        rw [h1, RankinSelbergOne.rK, hq_prime.divisors, Finset.sum_pair hq_prime.ne_one.symm]
        simp
      have hcop_P_D₂ : IsCoprime P D₂ := by
        have := GrossGenus.isCoprime_prod_sdiff hD_fund (Finset.singleton_subset_iff.mpr hP)
        rwa [Finset.prod_singleton] at this
      have hPD₂ : P * D₂ = D := by
        have h1 : (∏ Q ∈ ({P} : Finset ℤ), Q) * D₂ = ∏ Q ∈ GrossGenus.primeDiscrsOf hD_fund, Q := by
          rw [← Finset.prod_union Finset.disjoint_sdiff,
            Finset.union_sdiff_of_subset (Finset.singleton_subset_iff.mpr hP)]
        rwa [Finset.prod_singleton, GrossGenus.primeDiscrsOf_prod hD_fund] at h1
      have hchi_mul : TauTrack.S75.TwistFricke.chiD hD_fund (q : ℤ) =
          TauTrack.S75.TwistFricke.chiD hP_fund (q : ℤ) * TauTrack.S75.TwistFricke.chiD h₂_fund (q : ℤ) := by
        have hmul := TauCeti.Multiquadratic.fundamentalDiscriminantChar_mul hP_fund h₂_fund hcop_P_D₂ (q : ℤ)
        have hcongr : TauCeti.Multiquadratic.fundamentalDiscriminantChar D hD_fund (q : ℤ) =
            TauCeti.Multiquadratic.fundamentalDiscriminantChar (P * D₂) (hP_fund.mul h₂_fund hcop_P_D₂) (q : ℤ) := by
          have : ∀ (E₁ E₂ : ℤ) (h₁ : Int.IsFundamentalDiscr E₁) (h₂ : Int.IsFundamentalDiscr E₂)
              (_ : E₁ = E₂),
              TauCeti.Multiquadratic.fundamentalDiscriminantChar E₁ h₁ (q : ℤ) =
              TauCeti.Multiquadratic.fundamentalDiscriminantChar E₂ h₂ (q : ℤ) := by
            rintro E₁ E₂ h₁ h₂ rfl; rfl
          exact this _ _ _ _ hPD₂.symm
        simp only [TauTrack.S75.TwistFricke.chiD, TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply]
        rw [← Int.cast_mul]
        congr 1
        exact hcongr.trans hmul
      have hchiP_sq : (TauTrack.S75.TwistFricke.chiD hP_fund (q : ℤ)) ^ 2 = 1 :=
        chiD_sq_eq_one_of_coprime hP_fund (by rw [Int.natAbs_natCast]; exact hq_cop_P)
      have hcard_pos : ((Ideal.absNormFiber (𝓞 K) q).card : ℂ) ≠ 0 := by
        have hmem : 𝔮₀ ∈ Ideal.absNormFiber (𝓞 K) q := Ideal.mem_absNormFiber.mpr hk_eq
        exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨𝔮₀, hmem⟩).ne'
      have hmagic : ((Ideal.absNormFiber (𝓞 K) q).card : ℂ) * TauTrack.S75.TwistFricke.chiD hP_fund (q : ℤ) =
          TauTrack.S75.TwistFricke.chiD hP_fund (q : ℤ) + TauTrack.S75.TwistFricke.chiD h₂_fund (q : ℤ) := by
        have hcr : ((Ideal.absNormFiber (𝓞 K) q).card : ℂ) = 1 + TauTrack.S75.TwistFricke.chiD hD_fund (q : ℤ) := by
          simpa using hcard_rK
        rw [hcr, hchi_mul]
        linear_combination (TauTrack.S75.TwistFricke.chiD h₂_fund (q : ℤ)) * hchiP_sq
      have hmul_eq : ((Ideal.absNormFiber (𝓞 K) q).card : ℂ) * (χP (ClassGroup.mk0 𝔮₀) : ℂ) =
          ((Ideal.absNormFiber (𝓞 K) q).card : ℂ) * TauTrack.S75.TwistFricke.chiD hP_fund (q : ℤ) := by
        have hgen'' : ((Ideal.absNormFiber (𝓞 K) q).card : ℂ) * (χP (ClassGroup.mk0 𝔮₀) : ℂ) =
            TauTrack.S75.TwistFricke.chiD hP_fund (q : ℤ) + TauTrack.S75.TwistFricke.chiD h₂_fund (q : ℤ) := by
          simpa using hgen'
        exact hgen''.trans hmagic.symm
      rw [hk_eq]
      have hres := mul_left_cancel₀ hcard_pos hmul_eq
      simpa using hres
    · have h𝔮'1 : Ideal.absNorm 𝔮' = 1 := by rw [hk_eq] at hprod_norm; nlinarith [hq_prime.two_le]
      rw [Ideal.absNorm_eq_one_iff.mp h𝔮'1, Ideal.mul_top] at h𝔮'
      have hmk1 : ClassGroup.mk0 (⟨𝔮, mem_nonZeroDivisors_of_ne_zero h𝔮_ne⟩ :
          nonZeroDivisors (Ideal (𝓞 K))) = 1 := by
        rw [ClassGroup.mk0_eq_one_iff]; exact ⟨(q : 𝓞 K), h𝔮'.symm⟩
      rw [hmk1, map_one, Units.val_one, Int.cast_one, hk_eq, Nat.cast_pow, map_pow]
      have hq_cop_P : Nat.Coprime q P.natAbs := by
        rw [hk_eq] at h𝔮_cop
        exact (hcop_P_iff q).mpr (Nat.Coprime.coprime_dvd_left (dvd_pow_self q (by decide : 2 ≠ 0)) h𝔮_cop)
      have hsq : (TauTrack.S75.TwistFricke.chiD hP_fund (q : ℤ)) ^ 2 = 1 :=
        chiD_sq_eq_one_of_coprime hP_fund (by rw [Int.natAbs_natCast]; exact hq_cop_P)
      simpa using hsq.symm

end GenusCharAndRamified

/-! ## Section 3: 2-adic Hensel lifting and even-genus mod-64 congruence -/

section EvenGenus

end EvenGenus

/-! ## Section 4: Principal genus, `grossTraceInterior` class-pair formula, and 2-torsion -/

section PrincipalGenusAndTrace

lemma monoidHom_prod_apply {α G H : Type*} [CommGroup G] [CommGroup H]
    (s : Finset α) (f : α → G →* H) (x : G) :
    (∏ a ∈ s, f a) x = ∏ a ∈ s, f a x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => simp [Finset.prod_insert ha, ih]

open Classical in
/-- The 2-torsion subgroup of `Cl(K)` has cardinality `2^(t - 1)` where
`t = (primeDiscrsOf hD_fund).card`. -/
lemma card_clK_two_torsion {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))] :
    (Finset.univ.filter (fun g : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ↦ g * g = 1)).card =
      2 ^ ((GrossGenus.primeDiscrsOf hD_fund).card - 1) := by
  let K := QuadraticAlgebra ℚ (D : ℚ) 0
  have hK : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two (D : ℚ) 0
  have : NumberField.IsTotallyComplex K :=
    QuadraticAlgebra.isTotallyComplex_iff.mpr (Int.cast_lt_zero.mpr hD_neg)
  have : Fact (¬ IsSquare D) := ⟨fun ⟨r, hr⟩ ↦ by
    have : 0 ≤ r * r := mul_self_nonneg r
    omega⟩
  obtain ⟨θ, d, hmin, hgen, hsf⟩ :=
    NumberField.exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top (K := K) hK
  have hprod : ∏ P ∈ GrossGenus.primeDiscrsOf hD_fund, P = TauCeti.Multiquadratic.fundamentalDiscriminant d := by
    rw [GrossGenus.primeDiscrsOf_prod hD_fund]
    have h1 : NumberField.discr K = D :=
      QuadraticAlgebra.discr_eq_iff_isFundamentalDiscr.mpr hD_fund
    have h2 : NumberField.discr K = TauCeti.Multiquadratic.fundamentalDiscriminant d :=
      TauCeti.Multiquadratic.discr_eq_fundamentalDiscriminant hmin hgen hsf
    exact h1.symm.trans h2
  have hcard := TauCeti.Multiquadratic.card_genusFiber_mul_two_pow hmin hgen hsf
    (fun _ hP ↦ GrossGenus.isPrimeDiscriminant_of_mem_primeDiscrsOf hD_fund hP) hprod
    (0 : NumberField.NarrowClassGroup.ElementaryTwoQuotient K)
  set G := ClassGroup (𝓞 K)
  let e : NumberField.NarrowClassGroup K ≃* G := NumberField.NarrowClassGroup.toClassGroupEquiv
  have hcardG : Nat.card (NumberField.NarrowClassGroup K) = Fintype.card G := by
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]
  let sqHom : G →* G :=
    { toFun := fun g ↦ g * g
      map_one' := mul_one 1
      map_mul' := fun x y ↦ mul_mul_mul_comm x y x y }
  have hcard_sq : Nat.card {A : NumberField.NarrowClassGroup K //
      TauCeti.elementaryTwoQuotientMk A = 0} = Fintype.card sqHom.range := by
    have heq : {A : NumberField.NarrowClassGroup K // TauCeti.elementaryTwoQuotientMk A = 0} ≃
        sqHom.range :=
      { toFun := fun ⟨A, hA⟩ ↦
          ⟨e A, by
            rw [TauCeti.elementaryTwoQuotientMk_eq_zero_iff] at hA
            obtain ⟨B, hB⟩ := hA
            exact ⟨e B, by show e B * e B = e A; rw [← map_mul, ← hB]⟩⟩
        invFun := fun ⟨g, hg⟩ ↦
          ⟨e.symm g, by
            rw [TauCeti.elementaryTwoQuotientMk_eq_zero_iff]
            obtain ⟨x, hx⟩ := hg
            exact ⟨e.symm x, by show e.symm g = e.symm x * e.symm x; rw [← map_mul]; exact congrArg e.symm hx.symm⟩⟩
        left_inv := fun ⟨A, _⟩ ↦ Subtype.ext (e.symm_apply_apply A)
        right_inv := fun ⟨g, _⟩ ↦ Subtype.ext (e.apply_symm_apply g) }
    rw [Nat.card_congr heq, Nat.card_eq_fintype_card]
  rw [hcardG, hcard_sq] at hcard
  have hker_mul : Fintype.card sqHom.range * Fintype.card sqHom.ker = Fintype.card G := by
    have hq := Fintype.card_congr (QuotientGroup.quotientKerEquivRange sqHom).toEquiv
    rw [← hq, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      mul_comm, ← Subgroup.index_eq_card]
    exact Subgroup.card_mul_index sqHom.ker
  have hrange_pos : 0 < Fintype.card sqHom.range := Fintype.card_pos_iff.mpr ⟨⟨1, 1, mul_one 1⟩⟩
  have hker_eq : Fintype.card sqHom.ker = 2 ^ ((GrossGenus.primeDiscrsOf hD_fund).card - 1) :=
    mul_left_cancel₀ hrange_pos.ne' (hker_mul.trans hcard.symm)
  have hfilt_eq : (Finset.univ.filter (fun g : G ↦ g * g = 1)).card = Fintype.card sqHom.ker := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨g, hg⟩ ↦ ⟨g, (Finset.mem_filter.mp hg).2⟩
        invFun := fun ⟨g, hg⟩ ↦ ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hfilt_eq, hker_eq]

open Classical in
lemma two_mul_card_twoTorsion_eq_two_pow {D : ℤ} [NeZero D.natAbs]
    (hD_neg : D < 0) (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))] :
    2 * (Finset.univ.filter (fun g : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ↦
      g * g = 1)).card = 2 ^ (GrossGenus.primeDiscrsOf hD_fund).card := by
  have ht_pos : 1 ≤ (GrossGenus.primeDiscrsOf hD_fund).card := by
    by_contra h0
    have hempty : GrossGenus.primeDiscrsOf hD_fund = ∅ := Finset.card_eq_zero.mp (by omega)
    have hprod1 := GrossGenus.primeDiscrsOf_prod hD_fund
    rw [hempty, Finset.prod_empty] at hprod1
    omega
  rw [card_clK_two_torsion hD_neg hD_fund, ← pow_succ', Nat.sub_add_cancel ht_pos]

end PrincipalGenusAndTrace

end TauTrack.GrossZagier.GrossGenusTheory
