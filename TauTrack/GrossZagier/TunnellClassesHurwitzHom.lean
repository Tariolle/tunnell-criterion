
import TauTrack.GrossZagier.TunnellClassesHurwitzBoundary

set_option maxHeartbeats 1600000


/-!
Let `N ≡ 1, 2 (mod 4)`, `N > 1`, `D = −4N` fundamental, `K = ℚ(√D)`, `R = 𝓞_K`, `𝒪` the Hurwitz
order, and `α = φ_a`, `β = φ_c` two optimal embeddings (`phiV`). If `[𝔦]β = α` for a nonzero
integral ideal `𝔦` (`ActsI`: `𝒪β(𝔦) = 𝒪g`, `α = gβg⁻¹`), then

* `exists_sigma`: every nonzero `y ∈ 𝒪` with `αy = yβ` is `y = gβ(σ)` with `σ𝔦` integral and
  `nrd y = N(σ𝔦)`;
* `ncard_homSet`: `#{y ∈ 𝒪 : αy = yβ, nrd y = k} = 2·ν([𝔦], k)` for `k ≥ 1`, `ν(C, k)` the number
  of integral ideals of norm `k` in the class `C` (`GrossGenus.idealClassCount`);
* `exists_actsI`, `actsI_class_eq`: such an `𝔦` exists, and its class is determined by `(β, α)`
  (freeness of the action of the class group).

This is step 1 of `docs/TUNNELL-CLASSES-1-2.md` §11.3 for a fixed pair. Source of the method:
Gross, *Heights and the special values of L-series* (1987), Section 1 (recalled).
-/

open Quaternion NumberField Submodule QuadraticAlgebra
open scoped nonZeroDivisors

namespace TauTrack.GrossZagier.TunnellClasses

open TauTrack.GrossZagier TauTrack.GrossZagier.TunnellQuaternions
open TauTrack.S73.QuaternionOrders TauTrack.S73.OptimalEmbeddingsPic TauTrack.S73.HurwitzOrbits
open TauTrack.S73.HurwitzOrbitsQuadratic TauCeti.QuadraticOrder
open TauTrack.S73.HurwitzEmbeddings TauTrack.S73.HurwitzClassOne

section Field

variable {D : ℤ} [Fact (¬ IsSquare (D : ℚ))] [Fact (¬ IsSquare D)]

local notation "𝕂" => QuadraticAlgebra ℚ (D : ℚ) 0

/-- `[𝔦]β = α` for a nonzero integral ideal `𝔦`. -/
def ActsI (𝔦 : (Ideal (𝓞 𝕂))⁰) (β α : 𝕂 →+* B2) : Prop :=
  Acts hurwitz (FractionalIdeal.mk0 𝕂 𝔦) β α

omit [Fact (¬ IsSquare D)] in
/-- The units of `R` are `±1` (`D < −4`). -/
theorem units_eq_one_or_neg_one (hD : D < -4) (hfund : Int.IsFundamentalDiscr D)
    (u : (𝓞 𝕂)ˣ) : u = 1 ∨ u = -1 := by
  have hcard := GrossGenus.card_units_O_D (by omega : D < 0) hfund
  rw [if_neg (by omega), if_neg (by omega)] at hcard
  obtain ⟨y, -, hy⟩ := (Nat.card_eq_two_iff' (1 : (𝓞 𝕂)ˣ)).mp hcard
  have hm1 : (-1 : (𝓞 𝕂)ˣ) ≠ 1 := by
    intro h
    have h' := congrArg (fun v : (𝓞 𝕂)ˣ ↦ ((v : 𝓞 𝕂) : 𝕂)) h
    simp only [Units.val_neg, Units.val_one] at h'
    have h2 : ((-1 : 𝓞 𝕂) : 𝕂).re = ((1 : 𝓞 𝕂) : 𝕂).re := by rw [h']
    simp at h2
    norm_num at h2
  by_cases hu : u = 1
  · exact Or.inl hu
  · exact Or.inr ((hy u hu).trans (hy (-1) hm1).symm)

/-- Any optimal pair is related by an integral ideal. -/
theorem exists_actsI {N : ℕ} (hN4 : N % 4 = 1 ∨ N % 4 = 2) (hD : D = -(4 * N : ℤ))
    (hfund : Int.IsFundamentalDiscr D) {a c : ℤ × ℤ × ℤ} (ha : a ∈ vec3 N) (hc : c ∈ vec3 N) :
    ∃ 𝔦 : (Ideal (𝓞 𝕂))⁰, ActsI 𝔦 (phiV hD hc) (phiV hD ha) := by
  obtain ⟨I, hI⟩ := exists_acts hN4 hD hfund ⟨phiV hD hc, isOptimal_phiV hD hfund hc⟩
    ⟨phiV hD ha, isOptimal_phiV hD hfund ha⟩
  obtain ⟨r, J, hr, hIJ⟩ := FractionalIdeal.exists_eq_spanSingleton_mul (I : FractionalIdeal (𝓞 𝕂)⁰ 𝕂)
  have hr' : algebraMap (𝓞 𝕂) 𝕂 r ≠ 0 := by
    intro h
    exact hr (by simpa using h)
  have h1 := hI.spanUnit_mul _ hr'
  have hJ : (spanUnit _ hr' * I : (FractionalIdeal (𝓞 𝕂)⁰ 𝕂)ˣ).val = (J : FractionalIdeal _ _) := by
    rw [Units.val_mul, coe_spanUnit, hIJ, ← mul_assoc, FractionalIdeal.spanSingleton_mul_spanSingleton,
      mul_inv_cancel₀ hr', FractionalIdeal.spanSingleton_one, one_mul]
  have hJ0 : J ≠ ⊥ := by
    rintro rfl
    apply (spanUnit _ hr' * I).ne_zero
    rw [hJ]
    simp
  refine ⟨⟨J, mem_nonZeroDivisors_of_ne_zero hJ0⟩, ?_⟩
  have he : FractionalIdeal.mk0 𝕂 (⟨J, mem_nonZeroDivisors_of_ne_zero hJ0⟩ : (Ideal (𝓞 𝕂))⁰) =
      spanUnit _ hr' * I := Units.ext hJ.symm
  unfold ActsI
  rw [he]
  exact h1

/-- **Freeness**: the class of `𝔦` with `[𝔦]β = α` is determined by `(β, α)`. -/
theorem actsI_class_eq (hD0 : D < 0) {β α : 𝕂 →+* B2} (hβ : IsOptimal (𝓞 𝕂) hurwitz β)
    (hα : IsOptimal (𝓞 𝕂) hurwitz α) {𝔦 𝔧 : (Ideal (𝓞 𝕂))⁰} (h𝔦 : ActsI 𝔦 β α)
    (h𝔧 : ActsI 𝔧 β α) : ClassGroup.mk0 𝔦 = ClassGroup.mk0 𝔧 := by
  have e1 := smul_mk_eq_of_acts (φ := ⟨β, hβ⟩) (ψ := ⟨α, hα⟩) h𝔦
  have e2 := smul_mk_eq_of_acts (φ := ⟨β, hβ⟩) (ψ := ⟨α, hα⟩) h𝔧
  have e3 : ((FractionalIdeal.mk0 𝕂 𝔦)⁻¹ * FractionalIdeal.mk0 𝕂 𝔧) •
      (⟦⟨β, hβ⟩⟧ : EmbClass (𝓞 𝕂) 𝕂 hurwitz) = ⟦⟨β, hβ⟩⟧ := by
    rw [mul_smul, e2, ← e1, inv_smul_smul]
  obtain ⟨y, hy, hyI⟩ := (smul_mk_eq_self_iff ⟨β, hβ⟩
    (fun b hb ↦ centraliser_quadratic hD0 β b hb) _).mp e3
  have h𝔧' : FractionalIdeal.mk0 𝕂 𝔧 = FractionalIdeal.mk0 𝕂 𝔦 * spanUnit y hy := by
    rw [← hyI, mul_inv_cancel_left]
  rw [← ClassGroup.mk_mk0 (K := 𝕂), ← ClassGroup.mk_mk0 (K := 𝕂), h𝔧', map_mul]
  have hp : ClassGroup.mk 𝕂 (spanUnit (R := 𝓞 𝕂) y hy) = 1 := by
    rw [ClassGroup.mk_eq_one_iff, coe_spanUnit, FractionalIdeal.coe_spanSingleton]
    exact ⟨⟨y, rfl⟩⟩
  rw [hp, mul_one]

end Field

/-! ## Intertwiners of a fixed pair -/

section Count

variable {D : ℤ} [Fact (¬ IsSquare (D : ℚ))] [Fact (¬ IsSquare D)]

local notation "𝕂" => QuadraticAlgebra ℚ (D : ℚ) 0

variable {N : ℕ}

/-- The `y ∈ 𝒪` of norm `k` with `αy = yβ`. -/
def homSet (α β : B2) (k : ℕ) : Set B2 := {y | y ∈ hurwitz ∧ nrd y = k ∧ α * y = y * β}

omit [Fact (¬ IsSquare (D : ℚ))] [Fact (¬ IsSquare D)] in
theorem phiV_comm_iff (hD : D = -(4 * N : ℤ)) {a c : ℤ × ℤ × ℤ} (ha : a ∈ vec3 N)
    (hc : c ∈ vec3 N) (y : B2) :
    pureQ a.1 a.2.1 a.2.2 * y = y * pureQ c.1 c.2.1 c.2.2 ↔
      ∀ x : 𝕂, phiV hD ha x * y = y * phiV hD hc x := by
  constructor
  · intro h x
    rw [phiV_apply, phiV_apply]
    have e : ∀ e : ℤ × ℤ × ℤ, pureQ (2 * e.1) (2 * e.2.1) (2 * e.2.2) =
        (2 : ℚ) • pureQ e.1 e.2.1 e.2.2 := fun e ↦ by ext <;> simp [pureQ]
    rw [e a, e c, add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
      smul_mul_assoc, mul_smul_comm, h, one_mul, mul_one]
  · intro h
    have h' := h ⟨0, 1 / 2⟩
    rwa [phiV_half, phiV_half] at h'

/-- **An intertwiner is `gβ(σ)`** with `σ𝔦` integral of norm `nrd y`. -/
theorem exists_sigma (hD : D = -(4 * N : ℤ)) (hfund : Int.IsFundamentalDiscr D)
    {c : ℤ × ℤ × ℤ} (hc : c ∈ vec3 N) (𝔦 : (Ideal (𝓞 𝕂))⁰) (g : B2ˣ)
    (hg : om hurwitz * imU (phiV hD hc) (FractionalIdeal.mk0 𝕂 𝔦) = om hurwitz * span ℤ {(g : B2)})
    {y : B2} (hy : y ∈ hurwitz) (hy0 : y ≠ 0)
    (hyc : ∀ x : 𝕂, conj g (phiV hD hc) x * y = y * phiV hD hc x) :
    ∃ σ : 𝕂, ∃ hσ : σ ≠ 0, y = g * phiV hD hc σ ∧ ∃ 𝔟 : Ideal (𝓞 𝕂),
      (𝔟 : FractionalIdeal (𝓞 𝕂)⁰ 𝕂) = FractionalIdeal.spanSingleton _ σ *
        ((𝔦 : Ideal (𝓞 𝕂)) : FractionalIdeal (𝓞 𝕂)⁰ 𝕂) ∧
      om hurwitz * imU (phiV hD hc) (spanUnit σ hσ * FractionalIdeal.mk0 𝕂 𝔦) =
        om hurwitz * span ℤ {y} ∧ nrd y = Ideal.absNorm 𝔟 := by
  have hD0 : D < 0 := by
    rcases Nat.eq_zero_or_pos N with h | h
    · exact absurd ⟨0, by rw [hD, h]; simp⟩ (Fact.out : ¬ IsSquare D)
    · omega
  have hβ := isOptimal_phiV hD hfund hc
  have hnrd : nrd y ≠ 0 := fun h ↦
    hy0 ((TauTrack.S73.QuaternionOrders.nrd_eq_zero_iff (by norm_num) (by norm_num)).mp h)
  have hcomm : ∀ x, ((g⁻¹ * mkUnit y hnrd : B2ˣ) : B2) * phiV hD hc x =
      phiV hD hc x * ((g⁻¹ * mkUnit y hnrd : B2ˣ) : B2) := by
    intro x
    have h1 := hyc x
    simp only [conj_apply] at h1
    rw [Units.val_mul, coe_mkUnit, mul_assoc, ← h1, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      Units.inv_mul, one_mul, mul_assoc]
  obtain ⟨σ, hs⟩ := centraliser_quadratic hD0 (phiV hD hc) _ hcomm
  have hσ0 : σ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hs
    exact (g⁻¹ * mkUnit y hnrd).ne_zero hs.symm
  have hyg : y = (g : B2) * phiV hD hc σ := by
    rw [hs, Units.val_mul, ← mul_assoc, Units.mul_inv, one_mul, coe_mkUnit]
  have hJ' : om hurwitz * imU (phiV hD hc) (spanUnit σ hσ0 * FractionalIdeal.mk0 𝕂 𝔦) =
      om hurwitz * span ℤ {y} := by
    rw [imU_spanUnit_mul, ← mul_assoc, hg, mul_span_mul_span, hyg]
  have hle : ((spanUnit σ hσ0 * FractionalIdeal.mk0 𝕂 𝔦 : (FractionalIdeal (𝓞 𝕂)⁰ 𝕂)ˣ) :
      FractionalIdeal (𝓞 𝕂)⁰ 𝕂) ≤ 1 := by
    intro x hx
    have h1 : phiV hD hc x ∈ om hurwitz * span ℤ {y} := by
      rw [← hJ']
      simpa using Submodule.mul_mem_mul (one_mem_om hurwitz)
        (apply_mem_imU (φ := phiV hD hc) hx)
    obtain ⟨o, ho, hob⟩ := mem_om_mul_span.mp h1
    exact (hβ x).mp (hob ▸ hurwitz.mul_mem ho hy)
  obtain ⟨𝔟, h𝔟⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hle
  have hnorm := nrd_gen_eq_absNorm hD hfund hc 𝔟 (spanUnit σ hσ0 * FractionalIdeal.mk0 𝕂 𝔦)
    h𝔟.symm hJ'
  refine ⟨σ, hσ0, hyg, 𝔟, ?_, hJ', hnorm.2⟩
  rw [h𝔟, Units.val_mul, coe_spanUnit, FractionalIdeal.coe_mk0]

/-- The sign `±1`. -/
def sgnQ (e : Bool) : B2 := if e then 1 else -1

theorem nrd_sgnQ_mul (e : Bool) (y : B2) : nrd (sgnQ e * y) = nrd y := by
  cases e <;> simp [sgnQ, nrd]

theorem sgnQ_mem (e : Bool) : sgnQ e ∈ hurwitz := by
  cases e
  · exact hurwitz.neg_mem hurwitz.one_mem
  · exact hurwitz.one_mem

theorem span_sgnQ_mul (e : Bool) (y : B2) : span ℤ {sgnQ e * y} = span ℤ {y} := by
  cases e
  · simp only [sgnQ, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
    rw [← Set.neg_singleton, Submodule.span_neg]
  · simp [sgnQ]

/-- **`#{y ∈ 𝒪 : αy = yβ, nrd y = k} = 2·ν([𝔦], k)`.** -/
theorem ncard_homSet (hD : D = -(4 * N : ℤ)) (hN1 : 1 < N) (hfund : Int.IsFundamentalDiscr D)
    {a c : ℤ × ℤ × ℤ} (ha : a ∈ vec3 N) (hc : c ∈ vec3 N) {𝔦 : (Ideal (𝓞 𝕂))⁰}
    (h : ActsI 𝔦 (phiV hD hc) (phiV hD ha)) {k : ℕ} (hk : 0 < k) :
    (homSet (pureQ a.1 a.2.1 a.2.2) (pureQ c.1 c.2.1 c.2.2) k).ncard =
      2 * GrossGenus.idealClassCount (ClassGroup.mk0 𝔦) k := by
  classical
  have hD4 : D < -4 := by omega
  obtain ⟨g, hg, hgα⟩ := h
  have hβ := isOptimal_phiV hD hfund hc
  set T := (Ideal.absNormFiber (𝓞 𝕂) k).filter (fun 𝔟 ↦ ClassGroup.mk0 𝔟 = ClassGroup.mk0 𝔦)
    with hT
  have hσex : ∀ 𝔟 : T, ∃ σ : 𝕂, σ ≠ 0 ∧
      FractionalIdeal.spanSingleton (𝓞 𝕂)⁰ σ * (𝔦 : Ideal (𝓞 𝕂)) =
        ((𝔟 : (Ideal (𝓞 𝕂))⁰) : Ideal (𝓞 𝕂)) := fun 𝔟 ↦ by
    have h1 := (Finset.mem_filter.mp 𝔟.2).2
    obtain ⟨x, hx, hxe⟩ := (ClassGroup.mk0_eq_mk0_iff_exists_fraction_ring 𝕂).mp h1.symm
    exact ⟨x, hx, hxe⟩
  choose σ hσ0 hσe using hσex
  have hmemT : ∀ 𝔟 : T, Ideal.absNorm ((𝔟 : (Ideal (𝓞 𝕂))⁰) : Ideal (𝓞 𝕂)) = k := fun 𝔟 ↦
    Ideal.mem_absNormFiber.mp (Finset.mem_filter.mp 𝔟.2).1
  -- the base intertwiner of `𝔟`
  have hbase : ∀ 𝔟 : T,
      om hurwitz * imU (phiV hD hc) (spanUnit (σ 𝔟) (hσ0 𝔟) * FractionalIdeal.mk0 𝕂 𝔦) =
        om hurwitz * span ℤ {(g : B2) * phiV hD hc (σ 𝔟)} := fun 𝔟 ↦ by
    rw [imU_spanUnit_mul, ← mul_assoc, hg, mul_span_mul_span]
  have hcoe : ∀ 𝔟 : T, ((spanUnit (σ 𝔟) (hσ0 𝔟) * FractionalIdeal.mk0 𝕂 𝔦 :
      (FractionalIdeal (𝓞 𝕂)⁰ 𝕂)ˣ) : FractionalIdeal (𝓞 𝕂)⁰ 𝕂) =
        (((𝔟 : (Ideal (𝓞 𝕂))⁰) : Ideal (𝓞 𝕂)) : FractionalIdeal (𝓞 𝕂)⁰ 𝕂) := fun 𝔟 ↦ by
    rw [Units.val_mul, coe_spanUnit, FractionalIdeal.coe_mk0, hσe]
  have hbase_mem : ∀ 𝔟 : T, (g : B2) * phiV hD hc (σ 𝔟) ∈ hurwitz ∧
      nrd ((g : B2) * phiV hD hc (σ 𝔟)) = k := fun 𝔟 ↦ by
    have h1 := nrd_gen_eq_absNorm hD hfund hc _ _ (hcoe 𝔟) (hbase 𝔟)
    exact ⟨h1.1, by rw [h1.2, hmemT 𝔟]⟩
  have hcommg : ∀ s : 𝕂, pureQ a.1 a.2.1 a.2.2 * ((g : B2) * phiV hD hc s) =
      ((g : B2) * phiV hD hc s) * pureQ c.1 c.2.1 c.2.2 := fun s ↦ by
    have h1 := congrArg (fun f : 𝕂 →+* B2 ↦ f ⟨0, 1 / 2⟩) hgα
    simp only [conj_apply, phiV_half] at h1
    rw [h1, ← phiV_half hD hc, mul_assoc, mul_assoc, ← mul_assoc _ (g : B2), Units.inv_mul,
      one_mul, ← map_mul, mul_comm (⟨0, 1 / 2⟩ : 𝕂) s, map_mul, mul_assoc]
  let F : Bool × T → homSet (pureQ a.1 a.2.1 a.2.2) (pureQ c.1 c.2.1 c.2.2) k := fun p ↦
    ⟨sgnQ p.1 * ((g : B2) * phiV hD hc (σ p.2)),
      hurwitz.mul_mem (sgnQ_mem _) (hbase_mem p.2).1,
      by rw [nrd_sgnQ_mul, (hbase_mem p.2).2],
      by
        have h1 := hcommg (σ p.2)
        cases p.1 <;> simp only [sgnQ, Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul,
          mul_neg, h1]⟩
  have hbij : Function.Bijective F := by
    constructor
    · rintro ⟨e, 𝔟⟩ ⟨e', 𝔟'⟩ hF
      have hF' : sgnQ e * ((g : B2) * phiV hD hc (σ 𝔟)) =
          sgnQ e' * ((g : B2) * phiV hD hc (σ 𝔟')) := congrArg Subtype.val hF
      have hspan := congrArg (fun y ↦ om hurwitz * span ℤ {y}) hF'
      simp only [span_sgnQ_mul] at hspan
      rw [← hbase, ← hbase] at hspan
      have hJ := eq_of_om_mul_imU_eq hβ _ _ hspan
      have hJ' := congrArg (fun J : (FractionalIdeal (𝓞 𝕂)⁰ 𝕂)ˣ ↦
        (J : FractionalIdeal (𝓞 𝕂)⁰ 𝕂)) hJ
      simp only [hcoe] at hJ'
      have h𝔟 : 𝔟 = 𝔟' := Subtype.ext (Subtype.ext (FractionalIdeal.coeIdeal_injective hJ'))
      subst h𝔟
      have hne : nrd ((g : B2) * phiV hD hc (σ 𝔟)) ≠ 0 := by
        rw [(hbase_mem 𝔟).2]; exact_mod_cast hk.ne'
      have hs := mul_right_cancel_nrd hne hF'
      have he : e = e' := by
        cases e <;> cases e' <;> simp_all [sgnQ]
        all_goals
          have h2 := congrArg QuaternionAlgebra.re hs
          norm_num at h2
      rw [he]
    · rintro ⟨y, hy, hyk, hyc⟩
      have hy0 : y ≠ 0 := by
        rintro rfl
        simp [nrd] at hyk
        exact hk.ne' (by exact_mod_cast hyk.symm)
      have hyc' : ∀ x : 𝕂, conj g (phiV hD hc) x * y = y * phiV hD hc x := by
        rw [← hgα]; exact (phiV_comm_iff hD ha hc y).mp hyc
      obtain ⟨s, hs0, hys, 𝔟, h𝔟, -, hnrd⟩ := exists_sigma hD hfund hc 𝔦 g hg hy hy0 hyc'
      have h𝔟0 : 𝔟 ≠ ⊥ := by
        rintro rfl
        rw [Ideal.absNorm_bot] at hnrd
        rw [hnrd] at hyk
        exact hk.ne' (by exact_mod_cast hyk.symm)
      let 𝔟n : (Ideal (𝓞 𝕂))⁰ := ⟨𝔟, mem_nonZeroDivisors_of_ne_zero h𝔟0⟩
      have hmem : 𝔟n ∈ T := by
        rw [hT, Finset.mem_filter, Ideal.mem_absNormFiber]
        refine ⟨?_, ?_⟩
        · rw [hnrd] at hyk; exact_mod_cast hyk
        · exact ((ClassGroup.mk0_eq_mk0_iff_exists_fraction_ring 𝕂).mpr ⟨s, hs0, h𝔟.symm⟩).symm
      have h1 := hσe ⟨𝔟n, hmem⟩
      have h2 : FractionalIdeal.spanSingleton (𝓞 𝕂)⁰ (σ ⟨𝔟n, hmem⟩) =
          FractionalIdeal.spanSingleton (𝓞 𝕂)⁰ s := by
        have h𝔦0 : ((𝔦 : Ideal (𝓞 𝕂)) : FractionalIdeal (𝓞 𝕂)⁰ 𝕂) ≠ 0 :=
          FractionalIdeal.coeIdeal_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp 𝔦.2)
        exact mul_right_cancel₀ h𝔦0 (h1.trans h𝔟)
      obtain ⟨u, hu⟩ := FractionalIdeal.spanSingleton_eq_spanSingleton.mp h2
      rcases units_eq_one_or_neg_one hD4 hfund u with rfl | rfl
      · refine ⟨(true, ⟨𝔟n, hmem⟩), Subtype.ext ?_⟩
        simp only [F, sgnQ, ↓reduceIte, one_mul]
        rw [hys, ← hu, one_smul]
      · refine ⟨(false, ⟨𝔟n, hmem⟩), Subtype.ext ?_⟩
        simp only [F, sgnQ, Bool.false_eq_true, ↓reduceIte]
        rw [hys, ← hu, Units.neg_smul, one_smul, map_neg, mul_neg, neg_one_mul]
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective F hbij), Nat.card_prod,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, Nat.card_eq_fintype_card,
    Fintype.card_coe, GrossGenus.idealClassCount]

end Count

end TauTrack.GrossZagier.TunnellClasses
