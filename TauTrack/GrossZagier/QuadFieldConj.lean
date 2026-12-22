
import TauTrack.GrossZagier.Embeddings
import TauTrack.GrossZagier.GrossGenus
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Backport.Patch.Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Backport.Patch.Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
This module consolidates level-independent lemmas shared across the Gross–Zagier height-pairing
proofs at levels `N = 11` and `N = 37`:

1. **Geometry of numbers**: `fundamentalDomain_sublattice_measure` (covolume scaling for a
   finite-index sublattice).
2. **`M₂(ZMod p)` modules and left ideals**: `mat2_submodule_finrank`,
   `card_left_ideal_mat2_ne`, and `mat2_left_ideal_dim2_exists_vec`.
3. **Definite quaternion algebras `(c₁, c₃)` over `ℚ`**: `nrd_pos`, `nrd_mul`, `invQuat`,
   `mul_invQuat`, `invQuat_mul`, `nrd_invQuat`, and inner conjugation `conjQuat`.
4. **Imaginary quadratic field `K = ℚ(√D)` and its embeddings into `(c₁, c₃)`**:
   `not_isSquare_rat_of_neg`, `omegaD`, `omegaD_sq`, `omegaD_isIntegral`, `mem_O_K_iff_exists_int`,
   `two_smul_omegaD_sub_D`, `algHomOfSq`, `algHomOfSq_omegaD`, `phi_delta_sq`,
   `centralizer_K_in_quat`, `exists_conj_of_algHom`.
5. **Complex conjugation on `K`, `𝓞 K`, ideals, and `Cl(K)`**:
   `conjK`, `conjK_omegaD`, `conjK_invol`, `absNorm_span_singleton_eq_norm_K`, `conjOK`,
   `conjOK_invol`, `conjIdeal`, `mem_conjIdeal_iff`, `conjIdeal_mul`, `conjIdeal_span_int`,
   `conjIdeal_ne_bot`, `absNorm_conjIdeal`, `mul_conjIdeal_isPrincipal`,
   `classGroup_mk0_conjIdeal`, and `sum_idealClassCount_eq_rK`.
-/

namespace TauTrack.GrossZagier.QuadFieldConj

open Quaternion NumberField IsDedekindDomain
open TauTrack.GrossZagier (nrd mul_star_eq_nrd)
open TauTrack.GrossZagier.GrossGenus
open scoped NumberField Matrix

/-! ## Section 1: Geometry of numbers (sublattice covolume) -/

section FundamentalDomainMeasure

open scoped Pointwise

end FundamentalDomainMeasure

/-! ## Section 2: `M₂(ZMod p)`-modules and left ideals -/

section Mat2Modules

end Mat2Modules

/-! ## Section 3: Definite quaternion algebras `(c₁, c₃)` over `ℚ` -/

section DefiniteQuat

lemma nrd_mul {c₁ c₃ : ℚ} (a b : ℍ[ℚ, c₁, 0, c₃]) : nrd (a * b) = nrd a * nrd b := by
  simp only [nrd, QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
    QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
  ring

end DefiniteQuat

/-! ## Section 4: Imaginary quadratic field `ℚ(√D)` and embeddings into `(c₁, c₃)` -/

section QuadField

/-- If `D < 0` then `(D : ℚ)` is not a square. -/
lemma not_isSquare_rat_of_neg {D : ℤ} (hD : D < 0) : ¬ IsSquare (D : ℚ) := by
  rintro ⟨r, hr⟩
  have h1 : (0 : ℚ) ≤ r * r := mul_self_nonneg r
  have h2 : (D : ℚ) < 0 := Int.cast_lt_zero.mpr hD
  linarith

/-- Construct a `ℚ`-algebra homomorphism `ℚ(√D) →ₐ[ℚ] ℍ[ℚ, c₁, 0, c₃]` from `δ` with `δ² = D`. -/
def algHomOfSq {c₁ c₃ : ℚ} {D : ℤ} (δ : ℍ[ℚ, c₁, 0, c₃])
    (hδ : δ * δ = ((D : ℚ) : ℍ[ℚ, c₁, 0, c₃])) :
    QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] ℍ[ℚ, c₁, 0, c₃] where
  toFun z := z.re • (1 : ℍ[ℚ, c₁, 0, c₃]) + z.im • δ
  map_one' := by
    have h1 : (1 : QuadraticAlgebra ℚ (D : ℚ) 0) = ⟨1, 0⟩ := rfl
    rw [h1]; ext <;> simp
  map_mul' a b := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, zero_mul, add_zero]
    rw [add_mul, mul_add, mul_add]
    have h1 : (a.re • (1 : ℍ[ℚ, c₁, 0, c₃])) * (b.re • (1 : ℍ[ℚ, c₁, 0, c₃])) =
        (a.re * b.re) • (1 : ℍ[ℚ, c₁, 0, c₃]) := by
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, smul_smul]
    have h2 : (a.re • (1 : ℍ[ℚ, c₁, 0, c₃])) * (b.im • δ) = (a.re * b.im) • δ := by
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, smul_smul]
    have h3 : (a.im • δ) * (b.re • (1 : ℍ[ℚ, c₁, 0, c₃])) = (a.im * b.re) • δ := by
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_one, smul_smul]
    have h4 : (a.im • δ) * (b.im • δ) = ((D : ℚ) * (a.im * b.im)) • (1 : ℍ[ℚ, c₁, 0, c₃]) := by
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hδ, smul_smul]
      ext <;> simp; ring
    rw [h1, h2, h3, h4, add_smul, add_smul, mul_assoc]
    abel
  map_zero' := by
    have h0 : (0 : QuadraticAlgebra ℚ (D : ℚ) 0) = ⟨0, 0⟩ := rfl
    rw [h0]; ext <;> simp
  map_add' a b := by
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, add_smul]
    abel
  commutes' r := by
    have hr : algebraMap ℚ (QuadraticAlgebra ℚ (D : ℚ) 0) r = ⟨r, 0⟩ := rfl
    rw [hr]; ext <;> simp [Algebra.algebraMap_eq_smul_one]

end QuadField

/-! ## Section 5: Complex conjugation on `K = ℚ(√D)`, `𝓞 K`, ideals, and `Cl(K)` -/

section IdealConjugation

/-- Complex conjugation on `QuadraticAlgebra ℚ (D : ℚ) 0`. -/
def conjK (D : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0 →ₐ[ℚ] QuadraticAlgebra ℚ (D : ℚ) 0 where
  toFun z := ⟨z.re, -z.im⟩
  map_one' := by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' a b := by ext <;> simp; ring
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp; ring
  commutes' r := by ext <;> simp

lemma conjK_invol (D : ℤ) (α : QuadraticAlgebra ℚ (D : ℚ) 0) :
    conjK D (conjK D α) = α := by
  ext <;> simp [conjK]

lemma absNorm_span_singleton_eq_norm_K {D : ℤ} (hD_neg : D < 0)
    [Fact (¬ IsSquare (D : ℚ))] (α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) :
    (Ideal.absNorm (Ideal.span {α}) : ℚ) = α.1.re ^ 2 - (D : ℚ) * α.1.im ^ 2 := by
  have h1 : (Algebra.norm ℤ α : ℚ) = Algebra.norm ℚ (α : QuadraticAlgebra ℚ (D : ℚ) 0) :=
    Algebra.coe_norm_int α
  have h2 := Algebra.norm_quadraticAlgebra_apply (a := (D : ℚ)) (b := 0)
    (α : QuadraticAlgebra ℚ (D : ℚ) 0)
  have h3 := QuadraticAlgebra.norm_def (α : QuadraticAlgebra ℚ (D : ℚ) 0)
  have hnorm_eq : (Algebra.norm ℤ α : ℚ) = α.1.re ^ 2 - (D : ℚ) * α.1.im ^ 2 := by
    change (Algebra.norm ℤ α : ℚ) = (α : QuadraticAlgebra ℚ (D : ℚ) 0).re ^ 2 -
      (D : ℚ) * (α : QuadraticAlgebra ℚ (D : ℚ) 0).im ^ 2
    rw [h1, h2, h3]; ring
  have hnonneg : (0 : ℚ) ≤ α.1.re ^ 2 - (D : ℚ) * α.1.im ^ 2 := by
    have hDq : (D : ℚ) < 0 := Int.cast_lt_zero.mpr hD_neg
    nlinarith [sq_nonneg α.1.re, sq_nonneg α.1.im]
  have hznonneg : 0 ≤ Algebra.norm ℤ α := by
    exact_mod_cast (by rw [hnorm_eq]; exact hnonneg : (0 : ℚ) ≤ (Algebra.norm ℤ α : ℚ))
  rw [Ideal.absNorm_span_singleton, ← Int.cast_natCast, Int.natAbs_of_nonneg hznonneg, hnorm_eq]

noncomputable def conjOK {D : ℤ} [Fact (¬ IsSquare (D : ℚ))] :
    𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0) ≃+* 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0) where
  toFun α := ⟨conjK D α.1, by
    obtain ⟨p, hp_monic, hp_eval⟩ := α.2
    refine ⟨p, hp_monic, ?_⟩
    have h1 := congrArg (conjK D) hp_eval; rw [map_zero] at h1
    have hc : (conjK D).toRingHom.comp (algebraMap ℤ (QuadraticAlgebra ℚ (D : ℚ) 0)) =
        algebraMap ℤ (QuadraticAlgebra ℚ (D : ℚ) 0) := RingHom.ext fun n ↦ by simp
    have h2 := Polynomial.hom_eval₂ p (algebraMap ℤ (QuadraticAlgebra ℚ (D : ℚ) 0))
      (conjK D).toRingHom α.1
    rw [hc] at h2
    exact h2.symm.trans h1⟩
  invFun α := ⟨conjK D α.1, by
    obtain ⟨p, hp_monic, hp_eval⟩ := α.2
    refine ⟨p, hp_monic, ?_⟩
    have h1 := congrArg (conjK D) hp_eval; rw [map_zero] at h1
    have hc : (conjK D).toRingHom.comp (algebraMap ℤ (QuadraticAlgebra ℚ (D : ℚ) 0)) =
        algebraMap ℤ (QuadraticAlgebra ℚ (D : ℚ) 0) := RingHom.ext fun n ↦ by simp
    have h2 := Polynomial.hom_eval₂ p (algebraMap ℤ (QuadraticAlgebra ℚ (D : ℚ) 0))
      (conjK D).toRingHom α.1
    rw [hc] at h2
    exact h2.symm.trans h1⟩
  left_inv α := Subtype.ext (conjK_invol D α.1)
  right_inv α := Subtype.ext (conjK_invol D α.1)
  map_mul' α β := Subtype.ext (map_mul (conjK D) α.1 β.1)
  map_add' α β := Subtype.ext (map_add (conjK D) α.1 β.1)

lemma conjOK_invol {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    (α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) : conjOK (conjOK α) = α :=
  conjOK.left_inv α

noncomputable def conjIdeal {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) :
    Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) :=
  𝔞.map (conjOK (D := D)).toRingHom

lemma mem_conjIdeal_iff {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)))
    (α : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) :
    α ∈ conjIdeal 𝔞 ↔ conjOK α ∈ 𝔞 := by
  change α ∈ 𝔞.map (conjOK (D := D)).toRingHom ↔ conjOK α ∈ 𝔞
  have hsurj : Function.Surjective (conjOK (D := D)).toRingHom := conjOK.surjective
  constructor
  · intro h
    rw [Ideal.mem_map_iff_of_surjective _ hsurj] at h
    rcases h with ⟨β, hβ, rfl⟩
    change conjOK (conjOK β) ∈ 𝔞
    rwa [conjOK_invol]
  · intro h
    rw [Ideal.mem_map_iff_of_surjective _ hsurj]
    exact ⟨conjOK α, h, conjOK_invol α⟩

lemma conjIdeal_mul {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    (𝔞 𝔟 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) :
    conjIdeal (𝔞 * 𝔟) = conjIdeal 𝔞 * conjIdeal 𝔟 :=
  Ideal.map_mul _ 𝔞 𝔟

lemma conjIdeal_span_int {D : ℤ} [Fact (¬ IsSquare (D : ℚ))] (m : ℤ) :
    conjIdeal (Ideal.span {((m : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) =
      Ideal.span {((m : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} := by
  rw [conjIdeal, Ideal.map_span, Set.image_singleton, map_intCast]

lemma conjIdeal_ne_bot {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    {𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} (h𝔞 : 𝔞 ≠ ⊥) :
    conjIdeal 𝔞 ≠ ⊥ := by
  intro h0
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h𝔞
  have : conjOK x ∈ (⊥ : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) := by
    rw [← h0, mem_conjIdeal_iff, conjOK_invol]; exact hx
  rw [Ideal.mem_bot] at this
  exact hx0 (by rw [← conjOK_invol x, this, map_zero])

lemma mul_conjIdeal_isPrincipal {D : ℤ} (hD_neg : D < 0)
    [Fact (¬ IsSquare (D : ℚ))]
    (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) (h𝔞 : 𝔞 ≠ ⊥) :
    Submodule.IsPrincipal (𝔞 * conjIdeal 𝔞) := by
  suffices h : ∀ n : ℕ, ∀ (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))),
      𝔞 ≠ ⊥ → Ideal.absNorm 𝔞 = n → Submodule.IsPrincipal (𝔞 * conjIdeal 𝔞) by
    exact h (Ideal.absNorm 𝔞) 𝔞 h𝔞 rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro 𝔞 h𝔞 hn
    by_cases htop : 𝔞 = ⊤
    · subst htop
      have hconj_top : conjIdeal (⊤ : Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))) = ⊤ := by
        rw [eq_top_iff]; intro x _; rw [mem_conjIdeal_iff]; exact Submodule.mem_top
      rw [hconj_top, Ideal.mul_top]
      exact ⟨1, by simp [Ideal.submodule_span_eq]⟩
    · obtain ⟨𝔭, h𝔭_max, h𝔞_le_𝔭⟩ := Ideal.exists_le_maximal 𝔞 htop
      have h𝔭_prime : 𝔭.IsPrime := h𝔭_max.isPrime
      have h𝔭_ne_bot : 𝔭 ≠ ⊥ := fun h0 ↦ h𝔞 (le_bot_iff.mp (h0 ▸ h𝔞_le_𝔭))
      have h𝔭_ne_top : 𝔭 ≠ ⊤ := h𝔭_max.ne_top
      obtain ⟨𝔟, h𝔞_eq⟩ := Ideal.dvd_iff_le.mpr h𝔞_le_𝔭
      have h𝔟_ne : 𝔟 ≠ ⊥ := fun h0 ↦ h𝔞 (by rw [h𝔞_eq, h0, Ideal.mul_bot])
      have h𝔭_princ : Submodule.IsPrincipal (𝔭 * conjIdeal 𝔭) := by
        have hpos_p : 0 < Ideal.absNorm 𝔭 :=
          Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔭_ne_bot)
        have hgt1_p : 1 < Ideal.absNorm 𝔭 := by
          have : Ideal.absNorm 𝔭 ≠ 1 := fun h1 ↦ h𝔭_ne_top (Ideal.absNorm_eq_one_iff.mp h1)
          omega
        obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd (by omega : Ideal.absNorm 𝔭 ≠ 1)
        have hq_mem : ((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 := by
          have hN_mem : ((Ideal.absNorm 𝔭 : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 :=
            Ideal.absNorm_mem 𝔭
          have hmem_of_pow : ∀ m : ℕ, 0 < m → ((m : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 →
              ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ ((p : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 := by
            intro m
            induction m using Nat.strong_induction_on with
            | h m ihm =>
              intro hm hmem
              by_cases hm1 : m = 1
              · subst hm1; exfalso; rw [Nat.cast_one] at hmem
                exact h𝔭_ne_top (Ideal.eq_top_of_isUnit_mem 𝔭 hmem isUnit_one)
              · obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
                obtain ⟨k, rfl⟩ := hpm
                rw [Nat.cast_mul] at hmem
                rcases h𝔭_prime.mem_or_mem hmem with hp_mem | hk_mem
                · exact ⟨p, hp, dvd_mul_right p k, hp_mem⟩
                · have hk_pos : 0 < k := Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0] at hm)
                  have hk_lt : k < p * k := lt_mul_of_one_lt_left hk_pos hp.one_lt
                  obtain ⟨p', hp', hp'k, hp'mem⟩ := ihm k hk_lt hk_pos hk_mem
                  exact ⟨p', hp', dvd_mul_of_dvd_right hp'k p, hp'mem⟩
          obtain ⟨p₀, hp₀, _, hp₀_mem⟩ := hmem_of_pow (Ideal.absNorm 𝔭) hpos_p hN_mem
          have h𝔭_le_p₀ : Ideal.span {((p₀ : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} ≤ 𝔭 :=
            Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp₀_mem)
          have hdvd_norm : Ideal.absNorm 𝔭 ∣
              Ideal.absNorm (Ideal.span {((p₀ : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) :=
            Ideal.absNorm_dvd_absNorm_of_le h𝔭_le_p₀
          have hnorm_p₀ :
              Ideal.absNorm (Ideal.span {((p₀ : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) = p₀ ^ 2 := by
            have hq_norm :
                (Ideal.absNorm (Ideal.span {((p₀ : ℕ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) : ℚ) =
                  (p₀ : ℚ) ^ 2 := by
              rw [absNorm_span_singleton_eq_norm_K hD_neg]
              change (((p₀ : ℕ) : QuadraticAlgebra ℚ (D : ℚ) 0)).re ^ 2 -
                (D : ℚ) * (((p₀ : ℕ) : QuadraticAlgebra ℚ (D : ℚ) 0)).im ^ 2 = (p₀ : ℚ) ^ 2
              rw [QuadraticAlgebra.re_natCast, QuadraticAlgebra.im_natCast]; ring
            exact_mod_cast hq_norm
          rw [hnorm_p₀] at hdvd_norm
          have hq_eq : q = p₀ :=
            (Nat.prime_dvd_prime_iff_eq hq_prime hp₀).mp
              (hq_prime.dvd_of_dvd_pow (dvd_trans hq_dvd hdvd_norm))
          simpa [hq_eq] using hp₀_mem
        have hq_le : Ideal.span {((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} ≤ 𝔭 :=
          Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq_mem)
        obtain ⟨𝔮, hq_eq⟩ := Ideal.dvd_iff_le.mpr hq_le
        have hnorm_q :
            Ideal.absNorm (Ideal.span {((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) = q ^ 2 := by
          have hq_norm :
              (Ideal.absNorm (Ideal.span {((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) : ℚ) =
                (q : ℚ) ^ 2 := by
            rw [absNorm_span_singleton_eq_norm_K hD_neg]
            change (((q : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0)).re ^ 2 -
              (D : ℚ) * (((q : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0)).im ^ 2 = (q : ℚ) ^ 2
            rw [QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast]; push_cast; ring
          exact_mod_cast hq_norm
        by_cases h𝔮_top : 𝔮 = ⊤
        · rw [h𝔮_top, Ideal.mul_top] at hq_eq
          rw [← hq_eq, conjIdeal_span_int, Ideal.span_singleton_mul_span_singleton]
          exact ⟨((q : ℤ) : 𝓞 _) * ((q : ℤ) : 𝓞 _), by simp [Ideal.submodule_span_eq]⟩
        · have h𝔮_ne : 𝔮 ≠ ⊥ := fun h0 ↦ by
            rw [h0, Ideal.mul_bot] at hq_eq
            have : Ideal.absNorm (Ideal.span {((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))}) = 0 := by
              rw [hq_eq, Ideal.absNorm_bot]
            rw [hnorm_q] at this; exact pow_ne_zero 2 hq_prime.ne_zero this
          have hconj_eq : conjIdeal 𝔭 = 𝔮 := by
            have hconj_prime : (conjIdeal 𝔭).IsPrime := by
              rw [Ideal.isPrime_iff]
              refine ⟨fun htop' ↦ h𝔭_ne_top (by
                rw [eq_top_iff]; intro x _
                have := htop' ▸ (Submodule.mem_top : conjOK x ∈ ⊤)
                rwa [mem_conjIdeal_iff, conjOK_invol] at this), fun {x y} hxy ↦ ?_⟩
              rw [mem_conjIdeal_iff, map_mul] at hxy
              rcases h𝔭_prime.mem_or_mem hxy with hx | hy
              · left; rwa [mem_conjIdeal_iff]
              · right; rwa [mem_conjIdeal_iff]
            have hle_conj : 𝔭 * 𝔮 ≤ conjIdeal 𝔭 := by
              rw [← hq_eq, ← conjIdeal_span_int q, hq_eq, conjIdeal_mul]
              exact Ideal.mul_le_left
            have h𝔮_max : 𝔮.IsMaximal := by
              have hmul_n : Ideal.absNorm 𝔭 * Ideal.absNorm 𝔮 = q ^ 2 := by
                rw [← map_mul, ← hq_eq, hnorm_q]
              have hq_norm_eq : Ideal.absNorm 𝔮 = q := by
                have hgt1_q : 1 < Ideal.absNorm 𝔮 := by
                  have hpos_q : 0 < Ideal.absNorm 𝔮 :=
                    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔮_ne)
                  have hne1 : Ideal.absNorm 𝔮 ≠ 1 := fun h1 ↦ h𝔮_top (Ideal.absNorm_eq_one_iff.mp h1)
                  omega
                rcases (Nat.dvd_prime_pow hq_prime).mp
                    ⟨Ideal.absNorm 𝔭, by rw [mul_comm, hmul_n]⟩ with ⟨e, he, heq⟩
                rw [heq] at hmul_n hgt1_q ⊢
                have he1 : e = 1 := by
                  by_contra hne
                  interval_cases e
                  · simp at hgt1_q
                  · exact hne rfl
                  · rw [pow_two] at hmul_n
                    have : Ideal.absNorm 𝔭 = 1 := by nlinarith [hq_prime.pos]
                    omega
                simp [he1]
              obtain ⟨𝔪, h𝔪_max, h𝔮_le⟩ := Ideal.exists_le_maximal 𝔮 h𝔮_top
              have hdvd : Ideal.absNorm 𝔪 ∣ Ideal.absNorm 𝔮 :=
                Ideal.absNorm_dvd_absNorm_of_le h𝔮_le
              rw [hq_norm_eq] at hdvd
              rcases hq_prime.eq_one_or_self_of_dvd _ hdvd with h1 | heq
              · exact absurd (Ideal.absNorm_eq_one_iff.mp h1) h𝔪_max.ne_top
              · have h𝔪_eq : 𝔮 = 𝔪 := by
                  obtain ⟨𝔠, h𝔠⟩ := Ideal.dvd_iff_le.mpr h𝔮_le
                  have hnorm_c : Ideal.absNorm 𝔠 = 1 := by
                    have : Ideal.absNorm 𝔮 = Ideal.absNorm 𝔪 * Ideal.absNorm 𝔠 := by
                      rw [h𝔠, map_mul]
                    rw [hq_norm_eq, heq] at this
                    exact mul_left_cancel₀ hq_prime.ne_zero (by linarith)
                  rw [h𝔠, Ideal.absNorm_eq_one_iff.mp hnorm_c, Ideal.mul_top]
                rwa [h𝔪_eq]
            rcases hconj_prime.mul_le.mp hle_conj with hle_p | hle_q
            · have hpeq : 𝔭 = conjIdeal 𝔭 := h𝔭_max.eq_of_le hconj_prime.ne_top hle_p
              by_cases hpq : 𝔭 = 𝔮
              · rw [← hpeq, hpq]
              · exfalso
                have hnot_le : ¬ (𝔭 ≤ 𝔮) := fun hle ↦ hpq (h𝔭_max.eq_of_le h𝔮_max.ne_top hle)
                obtain ⟨α, hα_p, hα_nq⟩ := SetLike.not_le_iff_exists.mp hnot_le
                have hconj_α : conjOK α ∈ 𝔭 := by
                  rw [hpeq, mem_conjIdeal_iff, conjOK_invol]; exact hα_p
                have hnorm_int : ∃ k : ℤ,
                    α * conjOK α = ((k : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) := by
                  refine ⟨Algebra.norm ℤ α, Subtype.ext ?_⟩
                  have h1 : (Algebra.norm ℤ α : ℚ) = α.1.re ^ 2 - (D : ℚ) * α.1.im ^ 2 := by
                    have ha := Algebra.coe_norm_int α
                    have hb := Algebra.norm_quadraticAlgebra_apply (a := (D : ℚ)) (b := 0)
                      (α : QuadraticAlgebra ℚ (D : ℚ) 0)
                    have hc := QuadraticAlgebra.norm_def (α : QuadraticAlgebra ℚ (D : ℚ) 0)
                    change (Algebra.norm ℤ α : ℚ) = (α : QuadraticAlgebra ℚ (D : ℚ) 0).re ^ 2 -
                      (D : ℚ) * (α : QuadraticAlgebra ℚ (D : ℚ) 0).im ^ 2
                    rw [ha, hb, hc]; ring
                  change α.1 * conjK D α.1 =
                    ((Algebra.norm ℤ α : ℤ) : QuadraticAlgebra ℚ (D : ℚ) 0)
                  ext
                  · simp [conjK, QuadraticAlgebra.re_intCast, h1]; ring
                  · simp [conjK, QuadraticAlgebra.im_intCast]; ring
                obtain ⟨k, hk⟩ := hnorm_int
                have hk_mem : ((k : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 := by
                  rw [← hk]; exact Ideal.mul_mem_right (conjOK α) 𝔭 hα_p
                have hq_dvd_k : (q : ℤ) ∣ k := by
                  by_contra hndvd
                  have hcop : IsCoprime (q : ℤ) k :=
                    (Int.prime_iff_natAbs_prime.mpr
                      (by simpa using hq_prime)).coprime_iff_not_dvd.mpr hndvd
                  obtain ⟨a, b, hab⟩ := hcop
                  have h1_mem : (1 : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) ∈ 𝔭 := by
                    have hcast : (1 : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) =
                        ((a : ℤ) : 𝓞 _) * ((q : ℤ) : 𝓞 _) + ((b : ℤ) : 𝓞 _) * ((k : ℤ) : 𝓞 _) := by
                      exact_mod_cast hab.symm
                    rw [hcast]
                    exact Ideal.add_mem 𝔭 (Ideal.mul_mem_left 𝔭 _ hq_mem)
                      (Ideal.mul_mem_left 𝔭 _ hk_mem)
                  exact h𝔭_ne_top (Ideal.eq_top_of_isUnit_mem 𝔭 h1_mem isUnit_one)
                obtain ⟨t, ht⟩ := hq_dvd_k
                have hprod_q : α * conjOK α ∈ 𝔮 := by
                  have hmem_span :
                      α * conjOK α ∈ Ideal.span {((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} := by
                    rw [hk, ht, Int.cast_mul, Ideal.mem_span_singleton]
                    exact ⟨((t : ℤ) : 𝓞 _), rfl⟩
                  rw [hq_eq] at hmem_span
                  exact Ideal.mul_le_right hmem_span
                have hconj_q : conjOK α ∈ 𝔮 :=
                  (h𝔮_max.isPrime.mem_or_mem hprod_q).resolve_left hα_nq
                have hcop_pq : IsCoprime 𝔭 𝔮 := by
                  rw [Ideal.isCoprime_iff_sup_eq]
                  by_contra hne
                  have heq : 𝔭 = 𝔭 ⊔ 𝔮 := h𝔭_max.eq_of_le hne le_sup_left
                  have hqp : 𝔮 ≤ 𝔭 := heq ▸ le_sup_right
                  exact hpq (h𝔮_max.eq_of_le h𝔭_max.ne_top hqp).symm
                have hinf_eq :
                    𝔭 ⊓ 𝔮 = Ideal.span {((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} := by
                  rw [hq_eq]; exact (Ideal.mul_eq_inf_of_isCoprime hcop_pq).symm
                have hconj_span :
                    conjOK α ∈ Ideal.span {((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} := by
                  rw [← hinf_eq]; exact ⟨hconj_α, hconj_q⟩
                have hα_span :
                    α ∈ Ideal.span {((q : ℤ) : 𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0))} := by
                  rw [← conjIdeal_span_int q, mem_conjIdeal_iff]; exact hconj_span
                rw [hq_eq] at hα_span
                exact hα_nq (Ideal.mul_le_right hα_span)
            · exact (h𝔮_max.eq_of_le hconj_prime.ne_top hle_q).symm
          rw [hconj_eq, ← hq_eq]
          exact ⟨((q : ℤ) : 𝓞 _), by simp [Ideal.submodule_span_eq]⟩
      have h𝔟_lt : Ideal.absNorm 𝔟 < n := by
        rw [← hn, h𝔞_eq, map_mul]
        have hpos_b : 0 < Ideal.absNorm 𝔟 :=
          Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔟_ne)
        have hpos_p : 0 < Ideal.absNorm 𝔭 :=
          Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔭_ne_bot)
        have hne1 : Ideal.absNorm 𝔭 ≠ 1 := fun h1 ↦ h𝔭_ne_top (Ideal.absNorm_eq_one_iff.mp h1)
        exact lt_mul_of_one_lt_left hpos_b (by omega)
      obtain ⟨γ₁, hγ₁⟩ := h𝔭_princ
      obtain ⟨γ₂, hγ₂⟩ := ih (Ideal.absNorm 𝔟) h𝔟_lt 𝔟 h𝔟_ne rfl
      refine ⟨γ₁ * γ₂, ?_⟩
      rw [h𝔞_eq, conjIdeal_mul, show (𝔭 * 𝔟) * (conjIdeal 𝔭 * conjIdeal 𝔟) =
        (𝔭 * conjIdeal 𝔭) * (𝔟 * conjIdeal 𝔟) by ring]
      simp only [Ideal.submodule_span_eq] at hγ₁ hγ₂ ⊢
      rw [hγ₁, hγ₂, Ideal.span_singleton_mul_span_singleton]

lemma classGroup_mk0_conjIdeal {D : ℤ} (hD_neg : D < 0)
    [Fact (¬ IsSquare (D : ℚ))]
    (𝔞 : nonZeroDivisors (Ideal (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)))) :
    ClassGroup.mk0 ⟨conjIdeal 𝔞.1,
      mem_nonZeroDivisors_iff_ne_zero.mpr (conjIdeal_ne_bot (mem_nonZeroDivisors_iff_ne_zero.mp 𝔞.2))⟩ =
      (ClassGroup.mk0 𝔞)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← map_mul, ClassGroup.mk0_eq_one_iff]
  exact mul_conjIdeal_isPrincipal hD_neg 𝔞.1 (mem_nonZeroDivisors_iff_ne_zero.mp 𝔞.2)

lemma sum_idealClassCount_eq_rK {D : ℤ} [NeZero D.natAbs] (hD_neg : D < 0)
    (hD_fund : Int.IsFundamentalDiscr D) [Fact (¬ IsSquare (D : ℚ))]
    {m : ℕ} (_hm : 0 < m) :
    ∑ A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)),
        (GrossGenus.idealClassCount A m : ℂ) =
      RankinSelbergOne.rK hD_fund m := by
  have h1 := GrossGenus.sum_genusChar_idealClassCount_eq_rGenus hD_neg hD_fund
    (S := ∅) (Finset.empty_subset _) (n := m)
  have hchi_empty : ∀ A : ClassGroup (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)),
      (GrossGenus.genusCharClassGroup hD_neg hD_fund (S := ∅) (Finset.empty_subset _) A : ℂ) = 1 := by
    intro A
    rw [GrossGenus.genusCharClassGroup_eq_prod_singleton hD_neg hD_fund (Finset.empty_subset _)]
    simp
  simp_rw [hchi_empty, one_mul] at h1
  rw [h1]
  have hprod : ∏ P ∈ (∅ : Finset ℤ), P = 1 := rfl
  have hsdiff : GrossGenus.primeDiscrsOf hD_fund \ ∅ = GrossGenus.primeDiscrsOf hD_fund :=
    Finset.sdiff_empty
  have hD2 : ∏ Q ∈ GrossGenus.primeDiscrsOf hD_fund \ ∅, Q = D := by
    rw [hsdiff]; exact GrossGenus.primeDiscrsOf_prod hD_fund
  rw [← GrossGenus.rGenus_one_left hD_fund m]
  have : NeZero (∏ P ∈ (∅ : Finset ℤ), P).natAbs := ⟨by decide⟩
  have : NeZero (∏ Q ∈ GrossGenus.primeDiscrsOf hD_fund \ ∅, Q).natAbs := by
    rw [hD2]; infer_instance
  have hcongr : ∀ (E₁ E₂ : ℤ) [NeZero E₁.natAbs] [NeZero E₂.natAbs]
      (h₁ : Int.IsFundamentalDiscr E₁) (h₂ : Int.IsFundamentalDiscr E₂),
      E₁ = 1 → E₂ = D →
      GrossGenus.rGenus E₁ E₂ h₁ h₂ m =
        GrossGenus.rGenus 1 D Int.isFundamentalDiscr_one hD_fund m := by
    rintro _ _ _ _ _ _ rfl rfl; rfl
  exact hcongr _ _ _ _ hprod hD2

end IdealConjugation

end TauTrack.GrossZagier.QuadFieldConj
