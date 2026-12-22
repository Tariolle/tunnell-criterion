
import TauTrack.GrossZagier.TunnellClassesHurwitzReduce
import TauTrack.S73.HurwitzOrbitsQuadratic
import TauTrack.S73.OptimalEmbeddingsCount
import TauTrack.S73.HurwitzGauss
import TauTrack.S73.HurwitzClassOne
import TauTrack.GrossZagier.QuadFieldConj

set_option maxHeartbeats 1600000


/-!
Let `N ≡ 1, 2 (mod 4)` be squarefree, `D = −4N`, `K = ℚ(√D)`, `𝒪` the Hurwitz order. The integer
vectors `c` of norm `N` are the optimal embeddings `φ_c : 𝓞_K → 𝒪`, `√D ↦ 2c`
(`isOptimal_phiV`, `exists_vec3_of_isOptimal`). The S73 layer (`OptimalEmbeddingsPic`,
`HurwitzOrbits`) is instantiated here at `R = 𝓞 K`, so that the ideal counts of `GrossGenus`
apply: `rankTwo_ringOfIntegers`, and

* `exists_acts`: any two optimal embeddings `φ, ψ` are related by an invertible ideal,
  `𝒪φ(I) = 𝒪a`, `ψ = aφa⁻¹` (one orbit: `2` is ramified in `K`).

Source of the method: Gross, *Heights and the special values of L-series* (1987), Sections 1–3
(recalled); the proofs are those of the S73 files.
-/

open Quaternion NumberField Submodule QuadraticAlgebra
open scoped nonZeroDivisors

namespace TauTrack.GrossZagier.TunnellClasses

open TauTrack.GrossZagier TauTrack.GrossZagier.TunnellQuaternions
open TauTrack.S73.QuaternionOrders TauTrack.S73.OptimalEmbeddingsPic TauTrack.S73.HurwitzOrbits
open TauTrack.S73.HurwitzOrbitsQuadratic TauCeti.QuadraticOrder
open TauTrack.S73.HurwitzEmbeddings TauTrack.S73.HurwitzClassOne

/-- `I • [φ] = [ψ]` gives a generator: `𝒪φ(I) = 𝒪a`, `ψ = aφa⁻¹`. -/
theorem acts_of_smul_eq {R K B : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] [Ring B] [Nontrivial B] {𝒪 : Subalgebra ℤ B}
    [Fact (PrincipalImages R K 𝒪)] {I : (FractionalIdeal R⁰ K)ˣ} {φ ψ : Emb R K 𝒪}
    (h : I • (⟦φ⟧ : EmbClass R K 𝒪) = ⟦ψ⟧) : Acts 𝒪 I φ.1 ψ.1 := by
  rw [TauTrack.S73.OptimalEmbeddingsPic.smul_mk] at h
  obtain ⟨u, hu, hψ⟩ := emb_equiv_iff.mp (Quotient.exact h)
  obtain ⟨α, hα, hact⟩ := acts_act I φ
  refine ⟨u * α, ?_, ?_⟩
  · rw [hα, Units.val_mul, ← mul_span_mul_span, om_mul_span_unit hu]
  · rw [hψ, hact, TauTrack.S73.OptimalEmbeddingsPic.conj_mul]

section Field

variable {D : ℤ} [Fact (¬ IsSquare (D : ℚ))] [Fact (¬ IsSquare D)]

local notation "𝕂" => QuadraticAlgebra ℚ (D : ℚ) 0

omit [Fact (¬ IsSquare D)] in
theorem mem_one_iff_isIntegral (x : 𝕂) :
    x ∈ (1 : FractionalIdeal (𝓞 𝕂)⁰ 𝕂) ↔ IsIntegral ℤ x := by
  rw [FractionalIdeal.mem_one_iff]
  constructor
  · rintro ⟨r, rfl⟩
    exact RingOfIntegers.isIntegral_coe r
  · intro h
    exact ⟨⟨x, h⟩, rfl⟩

theorem mem_one_toSubalgebra_iff (hD4 : D % 4 = 0 ∨ D % 4 = 1)
    (hfund : Int.IsFundamentalDiscr D) (x : 𝕂) :
    x ∈ (1 : FractionalIdeal (toSubalgebra D hD4)⁰ 𝕂) ↔ IsIntegral ℤ x := by
  show x ∈ rSub (toSubalgebra D hD4) 𝕂 ↔ _
  rw [mem_rSub_iff, (toSubalgebra_eq_integralClosure_iff D hD4).mpr hfund]
  exact mem_integralClosure_iff ℤ _

/-- `[𝓞_K : m𝓞_K] = m²`. -/
theorem rankTwo_ringOfIntegers (hD4 : D % 4 = 0 ∨ D % 4 = 1)
    (hfund : Int.IsFundamentalDiscr D) : RankTwo (𝓞 𝕂) 𝕂 := by
  have h : rSub (𝓞 𝕂) 𝕂 = rSub (toSubalgebra D hD4) 𝕂 := by
    ext x
    rw [mem_rSub, mem_rSub, mem_one_iff_isIntegral, mem_one_toSubalgebra_iff hD4 hfund]
  intro m hm
  rw [h]
  exact rankTwo D hD4 m hm

/-- An embedding with `ψ((D + √D)/2) ∈ 𝒪` is optimal for the maximal order. -/
theorem isOptimal_of_generator (hD4 : D % 4 = 0 ∨ D % 4 = 1) (hfund : Int.IsFundamentalDiscr D)
    (ψ : 𝕂 →+* B2) (h : ψ (generator D) ∈ hurwitz) : IsOptimal (𝓞 𝕂) hurwitz ψ := by
  intro x
  rw [mem_one_iff_isIntegral, ← mem_one_toSubalgebra_iff hD4 hfund]
  exact TauTrack.S73.HurwitzGauss.isOptimal_of_fundamental D hD4 hfund ψ h x

/-- The ring map `ℚ(√D) → B` with `√D ↦ δ`. -/
noncomputable def embP (δ : B2) (hδ : δ * δ = ((D : ℚ) : B2)) : 𝕂 →+* B2 :=
  (QuadFieldConj.algHomOfSq δ hδ : 𝕂 →+* B2)

omit [Fact (¬ IsSquare (D : ℚ))] [Fact (¬ IsSquare D)] in
theorem ringHom_ext_sqrtD {ψ₁ ψ₂ : 𝕂 →+* B2} (h : ψ₁ (sqrtD D) = ψ₂ (sqrtD D)) : ψ₁ = ψ₂ := by
  refine RingHom.ext fun z ↦ ?_
  rw [eq_re_add_im z]
  simp only [map_add, map_mul, h, RingHom.map_rat_algebraMap]

omit [Fact (¬ IsSquare (D : ℚ))] [Fact (¬ IsSquare D)] in
theorem dbl_pureQ_sq {N : ℕ} (hD : D = -(4 * N : ℤ)) {c : ℤ × ℤ × ℤ} (hc : c ∈ vec3 N) :
    pureQ (2 * c.1) (2 * c.2.1) (2 * c.2.2) * pureQ (2 * c.1) (2 * c.2.1) (2 * c.2.2) =
      ((D : ℚ) : B2) := by
  rw [mem_vec3] at hc
  have hc' : ((c.1 : ℚ)) ^ 2 + (c.2.1 : ℚ) ^ 2 + (c.2.2 : ℚ) ^ 2 = N := by exact_mod_cast hc
  have hD' : (D : ℚ) = -(4 * N) := by rw [hD]; push_cast; ring
  ext <;> simp [pureQ] <;> linarith

/-- **The embedding of a vector of norm `N`**: `√D ↦ 2c`, `D = −4N`. -/
noncomputable def phiV {N : ℕ} (hD : D = -(4 * N : ℤ)) {c : ℤ × ℤ × ℤ} (hc : c ∈ vec3 N) :
    𝕂 →+* B2 :=
  embP (pureQ (2 * c.1) (2 * c.2.1) (2 * c.2.2)) (dbl_pureQ_sq hD hc)

omit [Fact (¬ IsSquare (D : ℚ))] [Fact (¬ IsSquare D)] in
theorem phiV_apply {N : ℕ} (hD : D = -(4 * N : ℤ)) {c : ℤ × ℤ × ℤ} (hc : c ∈ vec3 N) (z : 𝕂) :
    phiV hD hc z = z.re • (1 : B2) + z.im • pureQ (2 * c.1) (2 * c.2.1) (2 * c.2.2) := rfl

omit [Fact (¬ IsSquare (D : ℚ))] [Fact (¬ IsSquare D)] in
theorem phiV_sqrtD {N : ℕ} (hD : D = -(4 * N : ℤ)) {c : ℤ × ℤ × ℤ} (hc : c ∈ vec3 N) :
    phiV hD hc (sqrtD D) = pureQ (2 * c.1) (2 * c.2.1) (2 * c.2.2) := by
  rw [phiV_apply]
  simp [sqrtD]

omit [Fact (¬ IsSquare (D : ℚ))] [Fact (¬ IsSquare D)] in
theorem phiV_half {N : ℕ} (hD : D = -(4 * N : ℤ)) {c : ℤ × ℤ × ℤ} (hc : c ∈ vec3 N) :
    phiV hD hc ⟨0, 1 / 2⟩ = pureQ c.1 c.2.1 c.2.2 := by
  rw [phiV_apply]
  ext <;> simp [pureQ]

theorem isOptimal_phiV {N : ℕ} (hD : D = -(4 * N : ℤ)) (hfund : Int.IsFundamentalDiscr D)
    {c : ℤ × ℤ × ℤ} (hc : c ∈ vec3 N) : IsOptimal (𝓞 𝕂) hurwitz (phiV hD hc) := by
  refine isOptimal_of_generator (Or.inl (by omega)) hfund _ ?_
  have h : phiV hD hc (generator D) = (⟨((-(2 * N : ℤ) : ℤ) : ℚ), c.1, c.2.1, c.2.2⟩ : B2) := by
    rw [phiV_apply, hD]
    ext <;> simp [pureQ]
    ring
  rw [h]
  exact mem_hurwitz_of_int _ _ _ _

/-- **Every optimal embedding of `𝓞_K` is that of a vector of norm `N`.** -/
theorem exists_vec3_of_isOptimal {N : ℕ} (hN : 0 < N) (hD : D = -(4 * N : ℤ))
    (hfund : Int.IsFundamentalDiscr D) {ψ : 𝕂 →+* B2} (hψ : IsOptimal (𝓞 𝕂) hurwitz ψ) :
    ∃ c, ∃ hc : c ∈ vec3 N, ψ = phiV hD hc := by
  have hD4 : D % 4 = 0 ∨ D % 4 = 1 := Or.inl (by omega)
  have hd : D = 4 * (-(N : ℤ)) := by rw [hD]; ring
  have hmem : (⟨0, 1 / 2⟩ : 𝕂) ∈ (1 : FractionalIdeal (𝓞 𝕂)⁰ 𝕂) := by
    rw [mem_one_iff_isIntegral, ← mem_one_toSubalgebra_iff hD4 hfund]
    exact mem_one_of_mem D hD4 (sqrt_mem D hD4 hd)
  have hq := (hψ _).mpr hmem
  have hsq : ψ ⟨0, 1 / 2⟩ * ψ ⟨0, 1 / 2⟩ = ((0 : ℤ) : B2) * ψ ⟨0, 1 / 2⟩ - ((N : ℤ) : B2) := by
    rw [← map_mul, sqrt_mul_self D hd, map_sub, map_mul, map_intCast, map_intCast, neg_neg]
  obtain ⟨hre, hnrd⟩ := re_nrd_of_sq hsq (by positivity)
  obtain ⟨x, hx⟩ := hq
  rw [← hx] at hre hnrd
  have h1 : 2 * x 0 + x 3 = 0 := by
    have := twice_re x
    rw [hre] at this
    exact_mod_cast this.symm
  have h3 : x 3 = -2 * x 0 := by omega
  rw [nrd_ofCoord] at hnrd
  have h2 : x 0 ^ 2 + x 0 * x 3 + x 1 ^ 2 + x 1 * x 3 + x 2 ^ 2 + x 2 * x 3 + x 3 ^ 2 = N := by
    exact_mod_cast hnrd
  have hc : (x 1 - x 0, x 2 - x 0, -x 0) ∈ vec3 N := by
    rw [mem_vec3]
    rw [h3] at h2
    linear_combination h2
  have hpure : ψ ⟨0, 1 / 2⟩ = pureQ (x 1 - x 0) (x 2 - x 0) (-x 0) := by
    rw [← hx, ofCoord_hurB, h3]
    ext <;> simp [pureQ] <;> ring
  refine ⟨_, hc, ringHom_ext_sqrtD ?_⟩
  have hs : sqrtD D = (⟨0, 1 / 2⟩ : 𝕂) + ⟨0, 1 / 2⟩ := by
    ext <;> simp [sqrtD] <;> norm_num
  rw [phiV_sqrtD, hs, map_add, hpure]
  ext <;> simp [pureQ]
  all_goals ring

/-- **One orbit**: for `N ≡ 1, 2 (mod 4)` any two optimal embeddings of `𝓞_K`, `K = ℚ(√−N)`, are
related by an invertible ideal. -/
theorem exists_acts {N : ℕ} (hN4 : N % 4 = 1 ∨ N % 4 = 2) (hD : D = -(4 * N : ℤ))
    (hfund : Int.IsFundamentalDiscr D) (φ ψ : Emb (𝓞 𝕂) 𝕂 hurwitz) :
    ∃ I : (FractionalIdeal (𝓞 𝕂)⁰ 𝕂)ˣ, Acts hurwitz I φ.1 ψ.1 := by
  have hD0 : D < 0 := by omega
  have hD4 : D % 4 = 0 ∨ D % 4 = 1 := Or.inl (by omega)
  have hd : D = 4 * (-(N : ℤ)) := by rw [hD]; ring
  have hpi : ∃ I : (FractionalIdeal (𝓞 𝕂)⁰ 𝕂)ˣ,
      I • (⟦φ⟧ : EmbClass (𝓞 𝕂) 𝕂 hurwitz) = ⟦piConj φ⟧ := by
    rcases hN4 with h | h
    · have hmem : (⟨1, 1 / 2⟩ : 𝕂) ∈ (1 : FractionalIdeal (𝓞 𝕂)⁰ 𝕂) := by
        rw [mem_one_iff_isIntegral, ← mem_one_toSubalgebra_iff hD4 hfund]
        exact mem_one_of_mem D hD4 (one_add_sqrt_mem D hD4 hd)
      exact exists_smul_eq_piConj φ hmem (one_add_sqrt_mul_self D hd) (by omega) (by omega)
    · have hmem : (⟨0, 1 / 2⟩ : 𝕂) ∈ (1 : FractionalIdeal (𝓞 𝕂)⁰ 𝕂) := by
        rw [mem_one_iff_isIntegral, ← mem_one_toSubalgebra_iff hD4 hfund]
        exact mem_one_of_mem D hD4 (sqrt_mem D hD4 hd)
      exact exists_smul_eq_piConj φ hmem (sqrt_mul_self D hd) (by omega) (by omega)
  obtain ⟨ε, hε⟩ := exists_intertwiner_quadratic hD0 φ.1 ψ.1
  obtain ⟨I, h | h⟩ := orbit_cover (rankTwo_ringOfIntegers hD4 hfund) φ ψ ε hε
  · exact ⟨I, acts_of_smul_eq h.symm⟩
  · obtain ⟨I', hI'⟩ := hpi
    refine ⟨I * I', acts_of_smul_eq ?_⟩
    rw [mul_smul, hI', h]

end Field

/-! ## The generator of `𝒪φ(𝔟)` has reduced norm `N(𝔟)` -/

section Norm

variable {D : ℤ} [Fact (¬ IsSquare (D : ℚ))] [Fact (¬ IsSquare D)]

local notation "𝕂" => QuadraticAlgebra ℚ (D : ℚ) 0

omit [Fact (¬ IsSquare D)] in
/-- An element of `ℚ(√D)` with integral trace and norm is integral. -/
theorem isIntegral_of_trace_norm (x : 𝕂) {t n : ℤ} (ht : 2 * x.re = t)
    (hn : x.re ^ 2 - D * x.im ^ 2 = n) : IsIntegral ℤ x := by
  refine ⟨Polynomial.X ^ 2 + (Polynomial.C (-t) * Polynomial.X + Polynomial.C n),
    (Polynomial.monic_X_pow 2).add_of_left (lt_of_le_of_lt Polynomial.degree_linear_le
      (by rw [Polynomial.degree_X_pow]; exact_mod_cast Nat.one_lt_two)), ?_⟩
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_C]
  ext
  · simp [pow_two]
    linear_combination x.re * ht - hn
  · simp [pow_two]
    linear_combination x.im * ht

omit [Fact (¬ IsSquare D)] in
/-- The norm of an element of an ideal is a multiple of the norm of the ideal. -/
theorem normK_of_mem (hD0 : D < 0) {𝔟 : Ideal (𝓞 𝕂)} {s : 𝓞 𝕂} (hs : s ∈ 𝔟) :
    ∃ k : ℕ, s.1.re ^ 2 - (D : ℚ) * s.1.im ^ 2 = (Ideal.absNorm 𝔟 : ℚ) * k := by
  obtain ⟨k, hk⟩ := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem 𝔟).mpr hs)
  refine ⟨k, ?_⟩
  rw [← QuadFieldConj.absNorm_span_singleton_eq_norm_K hD0 s, hk]
  push_cast
  ring

omit [Fact (¬ IsSquare D)] in
/-- **`s·t̄ ∈ N(𝔟)𝓞_K` for `s, t ∈ 𝔟`**, from the trace and the norm. -/
theorem mul_conj_div_integral (hD0 : D < 0) {𝔟 : Ideal (𝓞 𝕂)} (h𝔟 : 𝔟 ≠ ⊥) {s t : 𝓞 𝕂}
    (hs : s ∈ 𝔟) (ht : t ∈ 𝔟) :
    IsIntegral ℤ (⟨(s.1.re * t.1.re - D * s.1.im * t.1.im) / Ideal.absNorm 𝔟,
      (s.1.im * t.1.re - s.1.re * t.1.im) / Ideal.absNorm 𝔟⟩ : 𝕂) := by
  obtain ⟨k1, h1⟩ := normK_of_mem hD0 hs
  obtain ⟨k2, h2⟩ := normK_of_mem hD0 ht
  obtain ⟨k3, h3⟩ := normK_of_mem hD0 (𝔟.add_mem hs ht)
  have hadd : (s + t).1 = s.1 + t.1 := rfl
  rw [hadd, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add] at h3
  have hn : (Ideal.absNorm 𝔟 : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (fun h ↦ h𝔟 (Ideal.absNorm_eq_zero_iff.mp h))
  refine isIntegral_of_trace_norm _ (t := k3 - k1 - k2) (n := k1 * k2) ?_ ?_
  · push_cast
    rw [← mul_div_assoc, div_eq_iff hn]
    linear_combination h3 - h1 - h2
  · push_cast
    rw [div_pow, div_pow, ← mul_div_assoc, ← sub_div, div_eq_iff (pow_ne_zero 2 hn)]
    linear_combination (t.1.re ^ 2 - D * t.1.im ^ 2) * h1 + (Ideal.absNorm 𝔟 : ℚ) * k1 * h2

omit [Fact (¬ IsSquare (D : ℚ))] [Fact (¬ IsSquare D)] in
theorem phiV_mul_star {N : ℕ} (hD : D = -(4 * N : ℤ)) {c : ℤ × ℤ × ℤ} (hc : c ∈ vec3 N)
    (z w : 𝕂) :
    phiV hD hc z * star (phiV hD hc w) =
      phiV hD hc ⟨z.re * w.re - D * z.im * w.im, z.im * w.re - z.re * w.im⟩ := by
  have hc0 := hc
  rw [mem_vec3] at hc0
  have hc' : ((c.1 : ℚ)) ^ 2 + (c.2.1 : ℚ) ^ 2 + (c.2.2 : ℚ) ^ 2 = N := by exact_mod_cast hc0
  have hD' : (D : ℚ) = -(4 * N) := by rw [hD]; push_cast; ring
  rw [phiV_apply, phiV_apply, phiV_apply]
  ext <;> simp [pureQ]
  · linear_combination (4 * z.im * w.im) * hc' + (z.im * w.im) * hD'
  all_goals ring

omit [Fact (¬ IsSquare (D : ℚ))] [Fact (¬ IsSquare D)] in
theorem nrd_phiV {N : ℕ} (hD : D = -(4 * N : ℤ)) {c : ℤ × ℤ × ℤ} (hc : c ∈ vec3 N) (z : 𝕂) :
    nrd (phiV hD hc z) = z.re ^ 2 - D * z.im ^ 2 := by
  have hc0 := hc
  rw [mem_vec3] at hc0
  have hc' : ((c.1 : ℚ)) ^ 2 + (c.2.1 : ℚ) ^ 2 + (c.2.2 : ℚ) ^ 2 = N := by exact_mod_cast hc0
  have hD' : (D : ℚ) = -(4 * N) := by rw [hD]; push_cast; ring
  rw [phiV_apply]
  simp [nrd, pureQ]
  linear_combination (4 * z.im ^ 2) * hc' + (z.im ^ 2) * hD'

/-- Bilinear extension from generators: if `p·q̄ ∈ n𝒪` on `P`, then on `𝒪P`. -/
theorem mul_star_mem_of_gen {P : Submodule ℤ B2} {n : ℚ}
    (h : ∀ p ∈ P, ∀ q ∈ P, ∃ o ∈ hurwitz, p * star q = n • o) :
    ∀ x ∈ om hurwitz * P, ∀ y ∈ om hurwitz * P, ∃ o ∈ hurwitz, x * star y = n • o := by
  intro x hx y hy
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro o₁ ho₁ p hp
    refine Submodule.mul_induction_on hy ?_ ?_
    · intro o₂ ho₂ q hq
      obtain ⟨o, ho, e⟩ := h p hp q hq
      refine ⟨o₁ * o * star o₂, hurwitz.mul_mem (hurwitz.mul_mem ho₁ ho) (star_mem ho₂), ?_⟩
      rw [star_mul, mul_assoc o₁, ← mul_assoc p, e, smul_mul_assoc, mul_smul_comm, mul_assoc]
    · rintro y₁ y₂ ⟨o, ho, e⟩ ⟨o', ho', e'⟩
      exact ⟨o + o', hurwitz.add_mem ho ho', by rw [star_add, mul_add, e, e', smul_add]⟩
  · rintro x₁ x₂ ⟨o, ho, e⟩ ⟨o', ho', e'⟩
    exact ⟨o + o', hurwitz.add_mem ho ho', by rw [add_mul, e, e', smul_add]⟩

/-- A rational number in the Hurwitz order is an integer. -/
theorem int_of_ratCast_mem {q : ℚ} (h : ((q : ℚ) : B2) ∈ hurwitz) : ∃ k : ℤ, q = k := by
  obtain ⟨x, hx⟩ := h
  rw [ofCoord_hurB] at hx
  have h3 := congrArg QuaternionAlgebra.imK hx
  have h0 := congrArg QuaternionAlgebra.re hx
  simp at h3 h0
  refine ⟨x 0, ?_⟩
  rw [← h0, h3]
  simp

/-- **The generator of `𝒪φ(𝔟)` has reduced norm `N(𝔟)`.** -/
theorem nrd_gen_eq_absNorm {N : ℕ} (hD : D = -(4 * N : ℤ)) (hfund : Int.IsFundamentalDiscr D)
    {c : ℤ × ℤ × ℤ} (hc : c ∈ vec3 N) (𝔟 : Ideal (𝓞 𝕂)) (I : (FractionalIdeal (𝓞 𝕂)⁰ 𝕂)ˣ)
    (hI : (I : FractionalIdeal (𝓞 𝕂)⁰ 𝕂) = (𝔟 : FractionalIdeal (𝓞 𝕂)⁰ 𝕂)) {a : B2}
    (ha : om hurwitz * imU (phiV hD hc) I = om hurwitz * span ℤ {a}) :
    a ∈ hurwitz ∧ nrd a = Ideal.absNorm 𝔟 := by
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · exact absurd ⟨0, by rw [hD, h]; simp⟩ (Fact.out : ¬ IsSquare D)
    · exact h
  have hD0 : D < 0 := by omega
  have h𝔟 : 𝔟 ≠ ⊥ := by
    rintro rfl
    exact I.ne_zero (by rw [hI]; simp)
  have hn : (Ideal.absNorm 𝔟 : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (fun h ↦ h𝔟 (Ideal.absNorm_eq_zero_iff.mp h))
  have hmemI : ∀ z : 𝕂, z ∈ (I : FractionalIdeal (𝓞 𝕂)⁰ 𝕂) ↔ ∃ s ∈ 𝔟, (s : 𝓞 𝕂).1 = z := by
    intro z
    rw [hI, FractionalIdeal.mem_coeIdeal]
    rfl
  have hopt := isOptimal_phiV hD hfund hc
  -- generators
  have L1 : ∀ p ∈ imU (phiV hD hc) I, ∀ q ∈ imU (phiV hD hc) I,
      ∃ o ∈ hurwitz, p * star q = (Ideal.absNorm 𝔟 : ℚ) • o := by
    intro p hp q hq
    obtain ⟨z, hz, rfl⟩ := mem_imU.mp hp
    obtain ⟨w, hw, rfl⟩ := mem_imU.mp hq
    obtain ⟨s, hs, rfl⟩ := (hmemI z).mp hz
    obtain ⟨t, ht, rfl⟩ := (hmemI w).mp hw
    have hr := mul_conj_div_integral hD0 h𝔟 hs ht
    refine ⟨_, (hopt _).mpr ((mem_one_iff_isIntegral _).mpr hr), ?_⟩
    rw [phiV_mul_star, phiV_apply, phiV_apply]
    ext <;> simp <;> field_simp
  have claim := mul_star_mem_of_gen L1
  have haM : a ∈ om hurwitz * imU (phiV hD hc) I := ha ▸ self_mem_om_mul_span hurwitz a
  have hM : om hurwitz * imU (phiV hD hc) I ≤ om hurwitz := by
    refine Submodule.mul_le.mpr fun o ho p hp ↦ ?_
    obtain ⟨z, hz, rfl⟩ := mem_imU.mp hp
    obtain ⟨s, hs, rfl⟩ := (hmemI z).mp hz
    exact hurwitz.mul_mem ho ((hopt _).mpr ((mem_one_iff_isIntegral _).mpr
      (RingOfIntegers.isIntegral_coe s)))
  have ha𝒪 : a ∈ hurwitz := hM haM
  refine ⟨ha𝒪, ?_⟩
  obtain ⟨k, hk⟩ := exists_nrd_eq_nat ha𝒪
  -- `N(𝔟) ∣ nrd a`
  have hdvd1 : Ideal.absNorm 𝔟 ∣ k := by
    obtain ⟨o, ho, e⟩ := claim a haM a haM
    have h1 : o = (Ideal.absNorm 𝔟 : ℚ)⁻¹ • (a * star a) := by
      rw [e, smul_smul, inv_mul_cancel₀ hn, one_smul]
    have ho' : (((k : ℚ) / Ideal.absNorm 𝔟 : ℚ) : B2) ∈ hurwitz := by
      convert ho using 1
      rw [h1, mul_star_eq_nrd, hk]
      ext <;> simp [div_eq_inv_mul]
    obtain ⟨j, hj⟩ := int_of_ratCast_mem ho'
    rw [div_eq_iff hn] at hj
    have : (k : ℤ) = j * Ideal.absNorm 𝔟 := by exact_mod_cast hj
    exact Int.natCast_dvd_natCast.mp ⟨j, by rw [this]; ring⟩
  -- `nrd a ∣ N(𝔟)`
  have hdvd2 : k ∣ Ideal.absNorm 𝔟 := by
    have hel : ∀ s ∈ 𝔟, (k : ℤ) ∣ Algebra.intNorm ℤ (𝓞 𝕂) s := by
      intro s hs
      have h1 : phiV hD hc s.1 ∈ om hurwitz * span ℤ {a} := by
        rw [← ha]
        have := Submodule.mul_mem_mul (one_mem_om hurwitz)
          (apply_mem_imU (φ := phiV hD hc) ((hmemI _).mpr ⟨s, hs, rfl⟩))
        rwa [one_mul] at this
      obtain ⟨o, ho, e⟩ := mem_om_mul_span.mp h1
      obtain ⟨j, hj⟩ := exists_nrd_eq_nat ho
      have h2 := congrArg nrd e
      rw [QuadFieldConj.nrd_mul, hj, hk, nrd_phiV,
        ← QuadFieldConj.absNorm_span_singleton_eq_norm_K hD0 s, Ideal.absNorm_span_singleton] at h2
      rw [Algebra.intNorm_eq_norm, ← Int.dvd_natAbs, Int.natCast_dvd_natCast]
      refine ⟨j, ?_⟩
      have h3 : (((Algebra.norm ℤ s).natAbs : ℕ) : ℚ) = ((k * j : ℕ) : ℚ) := by
        rw [← h2]; push_cast; ring
      exact_mod_cast h3
    have hmem : ((Ideal.absNorm 𝔟 : ℕ) : ℤ) ∈ Ideal.relNorm ℤ 𝔟 := by
      rw [Ideal.relNorm_int]
      exact Ideal.mem_span_singleton_self _
    have hle : Ideal.relNorm ℤ 𝔟 ≤ Ideal.span {(k : ℤ)} := by
      rw [Ideal.relNorm_apply]
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨s, hs, rfl⟩
      exact Ideal.mem_span_singleton.mpr (hel s hs)
    exact Int.natCast_dvd_natCast.mp (Ideal.mem_span_singleton.mp (hle hmem))
  rw [hk, Nat.dvd_antisymm hdvd2 hdvd1]

end Norm

end TauTrack.GrossZagier.TunnellClasses
