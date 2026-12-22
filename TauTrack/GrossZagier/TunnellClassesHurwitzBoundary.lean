
import TauTrack.GrossZagier.TunnellClassesHurwitzPic
import TauTrack.S73.HurwitzCount

set_option maxHeartbeats 1600000


/-!
Let `N ≡ 1, 2 (mod 4)`, `N > 1`, with `D = −4N` fundamental, `K = ℚ(√D)`, `R = 𝓞_K`, `𝒪` the
Hurwitz order. For a vector `c` of norm `N` write `β = φ_c` (`phiV`). This file proves

  `#{(α, β, b) : α, β ∈ E(N), b ∈ 𝒪, αb = bβ, nrd b = m} = 576·c₀·r_K(m)`   (`m ≥ 1`),

the statement `FineBoundary N` of `TunnellClassesHurwitzReduce`. The steps:

* `fineSet_zero`: `nrd(αb − bβ) = 0` and `nrd(αb + bβ) = 4Nm` mean `αb = bβ`, `nrd b = m`.
* `sum_ncard_eq_interSet`: for fixed `β`, the vector `α` is determined by `b` (`α = bβb⁻¹`), so the
  sum over `α` counts the set `interSet c N m` of `b ∈ 𝒪` of norm `m` with `bβb⁻¹ ∈ 𝒪`.
* `interPair_bijective`: **intertwiners are generators of `𝒪β(𝔞)`.** The map
  `(u, 𝔞) ↦ u·g_𝔞`, `𝒪ˣ × {𝔞 ⊆ R : N𝔞 = m} → interSet c N m`, with `𝒪β(𝔞) = 𝒪g_𝔞`, is a
  bijection. Surjectivity: `α = bβb⁻¹` is `[I]β` for some invertible `I` (`exists_acts`), with
  `𝒪β(I) = 𝒪g`, `α = gβg⁻¹`; then `g⁻¹b` centralises `β(K)`, so `b = gβ(s)` and
  `𝒪b = 𝒪β(sI)`; `b ∈ 𝒪` and optimality give `sI ⊆ R`, and `nrd b = N(sI)`
  (`nrd_gen_eq_absNorm`). Injectivity is Lemma L (`eq_of_om_mul_imU_eq`).
* `card_absNormFiber_eq_rK`: the number of ideals of norm `m` is `r_K(m)`
  (`QuadFieldConj.sum_idealClassCount_eq_rK`).
* `fineBoundary`: with `|E(N)| = 24·c₀` (Gauss, `card_vec3_eq`) and `|𝒪ˣ| = 24`.

This is step 1 of the construction sheet `docs/TUNNELL-CLASSES-1-2.md` §11.3 and its step 6 for
`y₋ = 0`. Source of the method: Gross, *Heights and the special values of L-series* (1987),
Section 1 (recalled); the proofs are those of the S73 files.
-/

open Quaternion NumberField Submodule QuadraticAlgebra
open scoped nonZeroDivisors

namespace TauTrack.GrossZagier.TunnellClasses

open TauTrack.GrossZagier TauTrack.GrossZagier.TunnellQuaternions
open TauTrack.S73.QuaternionOrders TauTrack.S73.OptimalEmbeddingsPic TauTrack.S73.HurwitzOrbits
open TauTrack.S73.HurwitzOrbitsQuadratic TauCeti.QuadraticOrder
open TauTrack.S73.HurwitzEmbeddings TauTrack.S73.HurwitzClassOne
open TauTrack.GrossZagier.RankinSelbergOne TauTrack.GrossZagier.GrossTraceLocal

/-! ## The boundary set -/

/-- `nrd(αb − bβ) = 0` and `nrd(αb + bβ) = 4Nm` mean `αb = bβ` and `nrd b = m`. -/
theorem fineSet_zero {N : ℕ} (hN : 0 < N) {a c : ℤ × ℤ × ℤ} (ha : a ∈ vec3 N) (hc : c ∈ vec3 N)
    (m : ℕ) :
    fineSet (pureQ a.1 a.2.1 a.2.2) (pureQ c.1 c.2.1 c.2.2) (4 * N * m) 0 =
      {b | b ∈ hurwitz ∧ nrd b = m ∧
        pureQ a.1 a.2.1 a.2.2 * b = b * pureQ c.1 c.2.1 c.2.2} := by
  ext b
  simp only [fineSet, Set.mem_ofPred_eq, Nat.cast_zero]
  have h := nrd_add_nrd_sub ha hc b
  have hN' : (4 * (N : ℚ)) ≠ 0 := by positivity
  constructor
  · rintro ⟨hb, h1, h2⟩
    have h0 := (TauTrack.S73.QuaternionOrders.nrd_eq_zero_iff (by norm_num) (by norm_num)).mp h2
    refine ⟨hb, ?_, sub_eq_zero.mp h0⟩
    rw [h1, h2] at h
    push_cast at h
    exact (mul_left_cancel₀ hN' (by linarith : 4 * (N : ℚ) * nrd b = 4 * N * m))
  · rintro ⟨hb, h1, h2⟩
    have h0 : nrd (pureQ a.1 a.2.1 a.2.2 * b - b * pureQ c.1 c.2.1 c.2.2) = 0 := by
      rw [h2, sub_self]; simp [nrd]
    refine ⟨hb, ?_, h0⟩
    rw [h0, h1] at h
    push_cast
    linarith

theorem mul_right_cancel_nrd {x y b : B2} (hb : nrd b ≠ 0) (h : x * b = y * b) : x = y := by
  have hu := congrArg (fun z : B2 ↦ z * (((mkUnit b hb)⁻¹ : B2ˣ) : B2)) h
  have e : ∀ z : B2, z * b * (((mkUnit b hb)⁻¹ : B2ˣ) : B2) = z := fun z ↦ by
    rw [mul_assoc]
    exact (mul_right_eq_self₀).mpr (Or.inl (Units.mul_inv (mkUnit b hb)))
  simpa only [e] using hu

theorem pureQ_injective {a a' : ℤ × ℤ × ℤ}
    (h : pureQ a.1 a.2.1 a.2.2 = pureQ a'.1 a'.2.1 a'.2.2) : a = a' := by
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  have h3 := congrArg QuaternionAlgebra.imK h
  simp only [pureQ, Int.cast_inj] at h1 h2 h3
  exact Prod.ext h1 (Prod.ext h2 h3)

/-- The `b ∈ 𝒪` of norm `m` with `bβb⁻¹ = α` for some vector `α` of norm `N`. -/
def interSet (c : ℤ × ℤ × ℤ) (N m : ℕ) : Set B2 :=
  {b | b ∈ hurwitz ∧ nrd b = m ∧
    ∃ a ∈ vec3 N, pureQ a.1 a.2.1 a.2.2 * b = b * pureQ c.1 c.2.1 c.2.2}

theorem finite_inter (c a : ℤ × ℤ × ℤ) (m : ℕ) :
    {b | b ∈ hurwitz ∧ nrd b = m ∧
      pureQ a.1 a.2.1 a.2.2 * b = b * pureQ c.1 c.2.1 c.2.2}.Finite :=
  (TauTrack.S73.HurwitzCount.finite_nrd_eq (m : ℤ)).subset fun b hb ↦
    ⟨hb.1, by rw [hb.2.1]; norm_cast⟩

/-- **For fixed `β`, `α` is determined by `b`.** -/
theorem sum_ncard_eq_interSet (c : ℤ × ℤ × ℤ) (N : ℕ) {m : ℕ} (hm : 0 < m) :
    ∑ a ∈ vec3 N, {b | b ∈ hurwitz ∧ nrd b = m ∧
        pureQ a.1 a.2.1 a.2.2 * b = b * pureQ c.1 c.2.1 c.2.2}.ncard =
      (interSet c N m).ncard := by
  classical
  have hset : interSet c N m =
      ↑((vec3 N).biUnion fun a ↦ (finite_inter c a m).toFinset) := by
    ext b
    simp only [interSet, Set.mem_ofPred_eq, Finset.coe_biUnion, Finset.mem_coe,
      Set.Finite.coe_toFinset, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨hb, h1, a, ha, h2⟩
      exact ⟨a, ha, hb, h1, h2⟩
    · rintro ⟨a, ha, hb, h1, h2⟩
      exact ⟨hb, h1, a, ha, h2⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Set.ncard_eq_toFinset_card _ (finite_inter c a m)]
  · intro a _ a' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro b hb hb'
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hb hb'
    have hnrd : nrd b ≠ 0 := by rw [hb.2.1]; exact_mod_cast hm.ne'
    apply hne
    apply pureQ_injective
    have h := hb.2.2.trans hb'.2.2.symm
    exact mul_right_cancel_nrd hnrd h

/-! ## Intertwiners are generators of `𝒪β(𝔞)` -/

section Field

variable {D : ℤ} [Fact (¬ IsSquare (D : ℚ))] [Fact (¬ IsSquare D)]

local notation "𝕂" => QuadraticAlgebra ℚ (D : ℚ) 0

omit [Fact (¬ IsSquare (D : ℚ))] [Fact (¬ IsSquare D)] in
theorem ringHom_ext_half {ψ₁ ψ₂ : 𝕂 →+* B2} (h : ψ₁ ⟨0, 1 / 2⟩ = ψ₂ ⟨0, 1 / 2⟩) :
    ψ₁ = ψ₂ := by
  refine ringHom_ext_sqrtD ?_
  have hs : sqrtD D = (⟨0, 1 / 2⟩ : 𝕂) + ⟨0, 1 / 2⟩ := by
    ext <;> simp [sqrtD] <;> norm_num
  rw [hs, map_add, map_add, h]

/-- The invertible fractional ideal of a nonzero integral ideal. -/
noncomputable def idealUnit (J : (Ideal (𝓞 𝕂))⁰) : (FractionalIdeal (𝓞 𝕂)⁰ 𝕂)ˣ :=
  Units.mk0 ((J : Ideal (𝓞 𝕂)) : FractionalIdeal (𝓞 𝕂)⁰ 𝕂)
    (FractionalIdeal.coeIdeal_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp J.2))

theorem coe_idealUnit (J : (Ideal (𝓞 𝕂))⁰) :
    ((idealUnit J : (FractionalIdeal (𝓞 𝕂)⁰ 𝕂)ˣ) : FractionalIdeal (𝓞 𝕂)⁰ 𝕂) =
      ((J : Ideal (𝓞 𝕂)) : FractionalIdeal (𝓞 𝕂)⁰ 𝕂) := rfl

/-- A generator of the left ideal `𝒪β(𝔞)` (class number one). -/
noncomputable def genOf {β : 𝕂 →+* B2} (hβ : IsOptimal (𝓞 𝕂) hurwitz β)
    (J : (Ideal (𝓞 𝕂))⁰) : B2ˣ :=
  (exists_gen classNumberOne hβ (idealUnit J)).choose

theorem genOf_spec {β : 𝕂 →+* B2} (hβ : IsOptimal (𝓞 𝕂) hurwitz β) (J : (Ideal (𝓞 𝕂))⁰) :
    om hurwitz * imU β (idealUnit J) = om hurwitz * span ℤ {(genOf hβ J : B2)} :=
  (exists_gen classNumberOne hβ (idealUnit J)).choose_spec

variable {N : ℕ}

/-- **`(u, 𝔞) ↦ u·g_𝔞`**, `𝒪β(𝔞) = 𝒪g_𝔞`, `β = φ_c`. -/
noncomputable def interPair (hD : D = -(4 * N : ℤ)) (hfund : Int.IsFundamentalDiscr D)
    {c : ℤ × ℤ × ℤ} (hc : c ∈ vec3 N) (m : ℕ)
    (p : hurwitz.toSubmonoid.units × Ideal.absNormFiber (𝓞 𝕂) m) : B2 :=
  ((p.1 : B2ˣ) : B2) * (genOf (isOptimal_phiV hD hfund hc) (p.2 : (Ideal (𝓞 𝕂))⁰) : B2)

theorem interPair_mem (hN : 0 < N) (hD : D = -(4 * N : ℤ)) (hfund : Int.IsFundamentalDiscr D)
    {c : ℤ × ℤ × ℤ} (hc : c ∈ vec3 N) (m : ℕ)
    (p : hurwitz.toSubmonoid.units × Ideal.absNormFiber (𝓞 𝕂) m) :
    interPair hD hfund hc m p ∈ interSet c N m := by
  have hβ := isOptimal_phiV hD hfund hc
  obtain ⟨u, J, hJ⟩ := p
  have hg := nrd_gen_eq_absNorm hD hfund hc (J : Ideal (𝓞 𝕂)) (idealUnit J) rfl (genOf_spec hβ J)
  have hu1 : ((u : B2ˣ) : B2) ∈ hurwitz := ((Submonoid.mem_units_iff _ _).mp u.2).1
  have hun : nrd ((u : B2ˣ) : B2) = 1 := TauTrack.S73.HurwitzCount.nrd_eq_one_of_mem_units u.2
  have hJm : Ideal.absNorm (J : Ideal (𝓞 𝕂)) = m := Ideal.mem_absNormFiber.mp hJ
  refine ⟨hurwitz.mul_mem hu1 hg.1, ?_, ?_⟩
  · show nrd (((u : B2ˣ) : B2) * (genOf hβ J : B2)) = m
    rw [nrd_mul, hun, hg.2, hJm, one_mul]
  have hopt : IsOptimal (𝓞 𝕂) hurwitz (conj ((u : B2ˣ) * genOf hβ J) (phiV hD hc)) := by
    rw [TauTrack.S73.OptimalEmbeddingsPic.conj_mul]
    exact isOptimal_conj_units (isOptimal_conj hβ (idealUnit J) (genOf_spec hβ J)) u.2
  obtain ⟨a, ha, he⟩ := exists_vec3_of_isOptimal hN hD hfund hopt
  refine ⟨a, ha, ?_⟩
  have h := congrArg (fun f : 𝕂 →+* B2 ↦ f ⟨0, 1 / 2⟩) he
  simp only [conj_apply, phiV_half] at h
  show pureQ a.1 a.2.1 a.2.2 * (((u : B2ˣ) : B2) * (genOf hβ J : B2)) =
    (((u : B2ˣ) : B2) * (genOf hβ J : B2)) * pureQ c.1 c.2.1 c.2.2
  rw [← h, ← Units.val_mul, Units.inv_mul_cancel_right]

theorem interPair_injective (hD : D = -(4 * N : ℤ)) (hfund : Int.IsFundamentalDiscr D)
    {c : ℤ × ℤ × ℤ} (hc : c ∈ vec3 N) (m : ℕ) :
    Function.Injective (interPair hD hfund hc m) := by
  have hβ := isOptimal_phiV hD hfund hc
  rintro ⟨u, J⟩ ⟨u', J'⟩ h
  simp only [interPair] at h
  have hspan : om hurwitz * span ℤ {(genOf hβ (J : (Ideal (𝓞 𝕂))⁰) : B2)} =
      om hurwitz * span ℤ {(genOf hβ (J' : (Ideal (𝓞 𝕂))⁰) : B2)} := by
    have e1 := om_mul_span_unit u.2 (span ℤ {(genOf hβ (J : (Ideal (𝓞 𝕂))⁰) : B2)})
    have e2 := om_mul_span_unit u'.2 (span ℤ {(genOf hβ (J' : (Ideal (𝓞 𝕂))⁰) : B2)})
    rw [mul_span_mul_span] at e1 e2
    rw [← e1, ← e2, h]
  have hJ : J = J' := by
    have h1 := eq_of_om_mul_imU_eq hβ _ _
      ((genOf_spec hβ _).trans (hspan.trans (genOf_spec hβ _).symm))
    have h2 := congrArg (fun I : (FractionalIdeal (𝓞 𝕂)⁰ 𝕂)ˣ ↦ (I : FractionalIdeal (𝓞 𝕂)⁰ 𝕂)) h1
    simp only [coe_idealUnit] at h2
    exact Subtype.ext (Subtype.ext (FractionalIdeal.coeIdeal_injective h2))
  subst hJ
  have hu : (u : B2ˣ) = u' := by
    have : (u : B2ˣ) * genOf hβ (J : (Ideal (𝓞 𝕂))⁰) = u' * genOf hβ (J : (Ideal (𝓞 𝕂))⁰) :=
      Units.ext (by simpa only [Units.val_mul] using h)
    exact mul_right_cancel this
  rw [Subtype.ext hu]

theorem interPair_surj (hN4 : N % 4 = 1 ∨ N % 4 = 2) (hD : D = -(4 * N : ℤ))
    (hfund : Int.IsFundamentalDiscr D) {c : ℤ × ℤ × ℤ} (hc : c ∈ vec3 N) {m : ℕ} (hm : 0 < m)
    {b : B2} (hb : b ∈ interSet c N m) : ∃ p, interPair hD hfund hc m p = b := by
  obtain ⟨hb𝒪, hbm, a, ha, hab⟩ := hb
  have hD0 : D < 0 := by omega
  have hnrd : nrd b ≠ 0 := by rw [hbm]; exact_mod_cast hm.ne'
  have hβ := isOptimal_phiV hD hfund hc
  have hα := isOptimal_phiV hD hfund ha
  have hab' : phiV hD ha = conj (mkUnit b hnrd) (phiV hD hc) := by
    refine ringHom_ext_half ?_
    rw [conj_apply, phiV_half, phiV_half, coe_mkUnit, ← hab]
    exact (Units.mul_inv_cancel_right _ (mkUnit b hnrd)).symm
  obtain ⟨I, g, hg, hgα⟩ := exists_acts hN4 hD hfund ⟨phiV hD hc, hβ⟩ ⟨phiV hD ha, hα⟩
  have hcomm : ∀ x, ((g⁻¹ * mkUnit b hnrd : B2ˣ) : B2) * phiV hD hc x =
      phiV hD hc x * ((g⁻¹ * mkUnit b hnrd : B2ˣ) : B2) := by
    intro x
    have h1 := congrArg (fun f : 𝕂 →+* B2 ↦ f x) (hgα.symm.trans hab')
    simp only [conj_apply] at h1
    have h2 : ((g : B2) * phiV hD hc x * ((g⁻¹ : B2ˣ) : B2)) * ((mkUnit b hnrd : B2ˣ) : B2) =
        ((mkUnit b hnrd : B2ˣ) : B2) * phiV hD hc x := by
      rw [h1, Units.inv_mul_cancel_right]
    calc ((g⁻¹ * mkUnit b hnrd : B2ˣ) : B2) * phiV hD hc x
        = ((g⁻¹ : B2ˣ) : B2) * (((mkUnit b hnrd : B2ˣ) : B2) * phiV hD hc x) := by
          rw [Units.val_mul, mul_assoc]
      _ = ((g⁻¹ : B2ˣ) : B2) * (((g : B2) * phiV hD hc x * ((g⁻¹ : B2ˣ) : B2)) *
            ((mkUnit b hnrd : B2ˣ) : B2)) := by rw [h2]
      _ = phiV hD hc x * ((g⁻¹ * mkUnit b hnrd : B2ˣ) : B2) := by
          rw [Units.val_mul, mul_assoc, mul_assoc, ← mul_assoc ((g⁻¹ : B2ˣ) : B2),
            Units.inv_mul, one_mul]
  obtain ⟨s, hs⟩ := centraliser_quadratic hD0 (phiV hD hc) _ hcomm
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [map_zero] at hs
    exact (g⁻¹ * mkUnit b hnrd).ne_zero hs.symm
  have hbg : b = (g : B2) * phiV hD hc s := by
    rw [hs, Units.val_mul, ← mul_assoc, Units.mul_inv, one_mul, coe_mkUnit]
  have hJ' : om hurwitz * imU (phiV hD hc) (spanUnit s hs0 * I) = om hurwitz * span ℤ {b} := by
    rw [imU_spanUnit_mul, ← mul_assoc, hg, mul_span_mul_span, hbg]
  have hle : ((spanUnit s hs0 * I : (FractionalIdeal (𝓞 𝕂)⁰ 𝕂)ˣ) : FractionalIdeal (𝓞 𝕂)⁰ 𝕂)
      ≤ 1 := by
    intro x hx
    have h1 : phiV hD hc x ∈ om hurwitz * span ℤ {b} := by
      rw [← hJ']
      simpa using Submodule.mul_mem_mul (one_mem_om hurwitz)
        (apply_mem_imU (φ := phiV hD hc) hx)
    obtain ⟨o, ho, hob⟩ := mem_om_mul_span.mp h1
    exact (hβ x).mp (hob ▸ hurwitz.mul_mem ho hb𝒪)
  obtain ⟨𝔞, h𝔞⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hle
  have h𝔞0 : 𝔞 ≠ ⊥ := by
    rintro rfl
    apply (spanUnit s hs0 * I).ne_zero
    rw [← h𝔞]
    simp
  have hnorm := nrd_gen_eq_absNorm hD hfund hc 𝔞 (spanUnit s hs0 * I) h𝔞.symm hJ'
  let Jn : (Ideal (𝓞 𝕂))⁰ := ⟨𝔞, mem_nonZeroDivisors_of_ne_zero h𝔞0⟩
  have hJn : idealUnit Jn = spanUnit s hs0 * I := Units.ext h𝔞
  have hmem : Jn ∈ Ideal.absNormFiber (𝓞 𝕂) m := by
    rw [Ideal.mem_absNormFiber]
    have h1 := hnorm.2
    rw [hbm] at h1
    exact_mod_cast h1.symm
  have hspan : om hurwitz * span ℤ {(genOf hβ Jn : B2)} =
      om hurwitz * span ℤ {((mkUnit b hnrd : B2ˣ) : B2)} := by
    rw [← genOf_spec, hJn, hJ', coe_mkUnit]
  refine ⟨(⟨_, units_of_span_eq hspan⟩, ⟨Jn, hmem⟩), ?_⟩
  show ((mkUnit b hnrd * (genOf hβ Jn)⁻¹ : B2ˣ) : B2) * (genOf hβ Jn : B2) = b
  rw [Units.val_mul, mul_assoc, Units.inv_mul, mul_one, coe_mkUnit]

/-- **`#interSet = 24·#{𝔞 ⊆ R : N𝔞 = m}`.** -/
theorem ncard_interSet (hN4 : N % 4 = 1 ∨ N % 4 = 2) (hD : D = -(4 * N : ℤ))
    (hfund : Int.IsFundamentalDiscr D) {c : ℤ × ℤ × ℤ} (hc : c ∈ vec3 N) {m : ℕ} (hm : 0 < m) :
    (interSet c N m).ncard = 24 * (Ideal.absNormFiber (𝓞 𝕂) m).card := by
  have hN : 0 < N := by omega
  have hbij : Function.Bijective (fun p ↦
      (⟨interPair hD hfund hc m p, interPair_mem hN hD hfund hc m p⟩ : interSet c N m)) := by
    refine ⟨fun p q h ↦ interPair_injective hD hfund hc m (congrArg Subtype.val h), ?_⟩
    rintro ⟨b, hb⟩
    obtain ⟨p, hp⟩ := interPair_surj hN4 hD hfund hc hm hb
    exact ⟨p, Subtype.ext hp⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_prod,
    TauTrack.S73.HurwitzCount.card_units, Nat.card_eq_fintype_card, Fintype.card_coe]

end Field

/-! ## Ideals of norm `m` and the boundary count -/

/-- **The number of ideals of norm `m` is `r_K(m)`.** -/
theorem card_absNormFiber_eq_rK {D : ℤ} [NeZero D.natAbs] [Fact (¬ IsSquare (D : ℚ))]
    (hD0 : D < 0) (hfund : Int.IsFundamentalDiscr D) {m : ℕ} (hm : 0 < m) :
    ((Ideal.absNormFiber (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) m).card : ℂ) = rK hfund m := by
  classical
  rw [← QuadFieldConj.sum_idealClassCount_eq_rK hD0 hfund hm,
    Finset.card_eq_sum_card_fiberwise (f := fun I ↦ ClassGroup.mk0 I) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
  push_cast
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  unfold GrossGenus.idealClassCount
  congr

/-- **`FineBoundary N`**: the triples `(α, β, b)` with `αb = bβ`, `nrd b = m ≥ 1` number
`576·c₀·r_K(m)`. -/
theorem fineBoundary {N : ℕ} (hN1 : 1 < N) (hN4 : N % 4 = 1 ∨ N % 4 = 2) {D : ℤ}
    [NeZero D.natAbs] (hD : D = -(4 * N : ℤ)) (hfund : Int.IsFundamentalDiscr D) :
    FineBoundary N hfund := by
  intro m hm
  have hN : 0 < N := by omega
  have hD0 : D < 0 := by omega
  have : Fact (¬ IsSquare ((D : ℤ) : ℚ)) := ⟨fun h ↦ by
    have h0 := h.nonneg
    have : ((D : ℤ) : ℚ) < 0 := by exact_mod_cast hD0
    linarith⟩
  have : Fact (¬ IsSquare D) := ⟨fun h ↦ by have h0 := h.nonneg; omega⟩
  have key : fineCount N (4 * N * m) 0 =
      (vec3 N).card * (24 * (Ideal.absNormFiber (𝓞 (QuadraticAlgebra ℚ (D : ℚ) 0)) m).card) := by
    unfold fineCount
    rw [Finset.sum_comm, Finset.card_eq_sum_ones, Finset.sum_mul, one_mul]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [← ncard_interSet hN4 hD hfund hc hm, ← sum_ncard_eq_interSet c N hm]
    exact Finset.sum_congr rfl fun a ha ↦ by rw [fineSet_zero hN ha hc]
  rw [key]
  push_cast
  rw [card_vec3_eq hN1 hN4 hD hfund, card_absNormFiber_eq_rK hD0 hfund hm]
  ring

end TauTrack.GrossZagier.TunnellClasses
