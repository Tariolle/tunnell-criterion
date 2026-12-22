
import TauTrack.GrossZagier.TunnellClassesHurwitzPairs
import TauTrack.S73.OptimalEmbeddingsCount

set_option maxHeartbeats 1600000


/-!
For `a, c ∈ E(N)` let `[a : c] = classOf a c ∈ Cl(K)` be the class of `𝔦` with `[𝔦]φ_c = φ_a`.

* `classOf_self`, `classOf_trans`: `[c : c] = 1`, `[a : c] = [e : c]·[a : e]`;
* `classOf_neg`: `[−a : −c] = [a : c]⁻¹` (`φ_{−a} = φ_a ∘ σ`, `σ` the conjugation of `K`, and
  `𝔦̄ ∼ 𝔦⁻¹`);
* `classOf_eq_classOf_iff`: `[a : c] = [a₀ : c]` iff `φ_a = uφ_{a₀}u⁻¹` for a unit `u` of `𝒪`;
* `card_fiber_classOf`: for fixed `c`, every class is `[a : c]` for exactly `12` vectors `a`
  (the `𝒪ˣ`-orbit of `φ_{a₀}`, of size `24/#{±1}`);
* `sum_classOf`: `Σ_{a ∈ E(N)} f([a : c]) = 12·Σ_X f(X)`.
-/

open Quaternion NumberField Submodule QuadraticAlgebra
open scoped nonZeroDivisors

namespace TauTrack.GrossZagier.TunnellClasses

open TauTrack.GrossZagier TauTrack.GrossZagier.TunnellQuaternions
open TauTrack.S73.QuaternionOrders TauTrack.S73.OptimalEmbeddingsPic TauTrack.S73.HurwitzOrbits
open TauTrack.S73.HurwitzOrbitsQuadratic TauCeti.QuadraticOrder
open TauTrack.S73.HurwitzEmbeddings TauTrack.S73.HurwitzClassOne
open TauTrack.GrossZagier.QuadFieldConj (conjK conjOK conjIdeal conjIdeal_ne_bot mem_conjIdeal_iff
  conjOK_invol classGroup_mk0_conjIdeal)

section Field

variable {D : ℤ} [Fact (¬ IsSquare (D : ℚ))] [Fact (¬ IsSquare D)]

local notation "𝕂" => QuadraticAlgebra ℚ (D : ℚ) 0

variable {N : ℕ}

theorem actsI_conj_units {𝔦 : (Ideal (𝓞 𝕂))⁰} {β α : 𝕂 →+* B2} (h : ActsI 𝔦 β α) {u : B2ˣ}
    (hu : u ∈ hurwitz.toSubmonoid.units) : ActsI 𝔦 β (conj u α) := by
  obtain ⟨g, hg, rfl⟩ := h
  refine ⟨u * g, ?_, by rw [TauTrack.S73.OptimalEmbeddingsPic.conj_mul]⟩
  rw [hg, Units.val_mul, ← mul_span_mul_span, om_mul_span_unit hu]

theorem actsI_mul {𝔦 𝔧 : (Ideal (𝓞 𝕂))⁰} {β α γ : 𝕂 →+* B2} (h : ActsI 𝔦 β α)
    (h' : ActsI 𝔧 α γ) : ActsI (𝔦 * 𝔧) β γ := by
  unfold ActsI at *
  rw [map_mul]
  exact h.mul h'

theorem classOf_spec (hN4 : N % 4 = 1 ∨ N % 4 = 2) (hD : D = -(4 * N : ℤ))
    (hfund : Int.IsFundamentalDiscr D) {a c : ℤ × ℤ × ℤ} (ha : a ∈ vec3 N) (hc : c ∈ vec3 N) :
    ∃ 𝔦 : (Ideal (𝓞 𝕂))⁰, ActsI 𝔦 (phiV hD hc) (phiV hD ha) ∧
      classOf hN4 hD hfund a c = ClassGroup.mk0 𝔦 := by
  refine ⟨_, (exists_actsI hN4 hD hfund ha hc).choose_spec, ?_⟩
  rw [classOf, dite_cond_eq_true (eq_true ⟨ha, hc⟩)]

theorem classOf_eq (hN4 : N % 4 = 1 ∨ N % 4 = 2) (hD : D = -(4 * N : ℤ))
    (hfund : Int.IsFundamentalDiscr D) {a c : ℤ × ℤ × ℤ} (ha : a ∈ vec3 N) (hc : c ∈ vec3 N)
    {𝔦 : (Ideal (𝓞 𝕂))⁰} (h : ActsI 𝔦 (phiV hD hc) (phiV hD ha)) :
    classOf hN4 hD hfund a c = ClassGroup.mk0 𝔦 := by
  have hD0 : D < 0 := by omega
  obtain ⟨𝔧, h𝔧, he⟩ := classOf_spec hN4 hD hfund ha hc
  rw [he]
  exact actsI_class_eq hD0 (isOptimal_phiV hD hfund hc) (isOptimal_phiV hD hfund ha) h𝔧 h

theorem classOf_self (hN4 : N % 4 = 1 ∨ N % 4 = 2) (hD : D = -(4 * N : ℤ))
    (hfund : Int.IsFundamentalDiscr D) {c : ℤ × ℤ × ℤ} (hc : c ∈ vec3 N) :
    classOf hN4 hD hfund c c = 1 := by
  have h : ActsI (1 : (Ideal (𝓞 𝕂))⁰) (phiV hD hc) (phiV hD hc) := by
    unfold ActsI
    rw [map_one]
    exact Acts.one_self (isOptimal_phiV hD hfund hc)
  rw [classOf_eq hN4 hD hfund hc hc h, map_one]

/-- **`[a : c] = [e : c]·[a : e]`.** -/
theorem classOf_trans (hN4 : N % 4 = 1 ∨ N % 4 = 2) (hD : D = -(4 * N : ℤ))
    (hfund : Int.IsFundamentalDiscr D) {a c e : ℤ × ℤ × ℤ} (ha : a ∈ vec3 N) (hc : c ∈ vec3 N)
    (he : e ∈ vec3 N) :
    classOf hN4 hD hfund a c = classOf hN4 hD hfund e c * classOf hN4 hD hfund a e := by
  obtain ⟨𝔦, h𝔦, e𝔦⟩ := classOf_spec hN4 hD hfund he hc
  obtain ⟨𝔧, h𝔧, e𝔧⟩ := classOf_spec hN4 hD hfund ha he
  rw [classOf_eq hN4 hD hfund ha hc (actsI_mul h𝔦 h𝔧), map_mul, e𝔦, e𝔧]

omit [Fact (¬ IsSquare (D : ℚ))] [Fact (¬ IsSquare D)] in
theorem phiV_neg (hD : D = -(4 * N : ℤ)) {c : ℤ × ℤ × ℤ} (hc : c ∈ vec3 N) (x : 𝕂) :
    phiV hD (neg_mem_vec3 hc) x = phiV hD hc (conjK D x) := by
  rw [phiV_apply, phiV_apply]
  ext <;> simp [pureQ, conjK]

/-- The conjugate of a nonzero ideal. -/
noncomputable def conjNZ (𝔦 : (Ideal (𝓞 𝕂))⁰) : (Ideal (𝓞 𝕂))⁰ :=
  ⟨conjIdeal 𝔦.1, mem_nonZeroDivisors_iff_ne_zero.mpr
    (conjIdeal_ne_bot (mem_nonZeroDivisors_iff_ne_zero.mp 𝔦.2))⟩

theorem imU_neg_conj (hD : D = -(4 * N : ℤ)) {c : ℤ × ℤ × ℤ} (hc : c ∈ vec3 N)
    (𝔦 : (Ideal (𝓞 𝕂))⁰) :
    imU (phiV hD (neg_mem_vec3 hc)) (FractionalIdeal.mk0 𝕂 (conjNZ 𝔦)) =
      imU (phiV hD hc) (FractionalIdeal.mk0 𝕂 𝔦) := by
  ext b
  simp only [mem_imU, FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal]
  constructor
  · rintro ⟨x, ⟨r, hr, rfl⟩, rfl⟩
    refine ⟨_, ⟨conjOK r, (mem_conjIdeal_iff _ r).mp hr, rfl⟩, ?_⟩
    rw [phiV_neg]
    rfl
  · rintro ⟨x, ⟨r, hr, rfl⟩, rfl⟩
    refine ⟨_, ⟨conjOK r, (mem_conjIdeal_iff _ _).mpr (by rwa [conjOK_invol]), rfl⟩, ?_⟩
    rw [phiV_neg]
    show phiV hD hc (conjK D (conjK D (r : 𝕂))) = _
    rw [QuadFieldConj.conjK_invol]

/-- **`[−a : −c] = [a : c]⁻¹`.** -/
theorem classOf_neg (hN4 : N % 4 = 1 ∨ N % 4 = 2) (hD : D = -(4 * N : ℤ))
    (hfund : Int.IsFundamentalDiscr D) {a c : ℤ × ℤ × ℤ} (ha : a ∈ vec3 N) (hc : c ∈ vec3 N) :
    classOf hN4 hD hfund (-a) (-c) = (classOf hN4 hD hfund a c)⁻¹ := by
  have hD0 : D < 0 := by omega
  obtain ⟨𝔦, ⟨g, hg, hgα⟩, e𝔦⟩ := classOf_spec hN4 hD hfund ha hc
  have h : ActsI (conjNZ 𝔦) (phiV hD (neg_mem_vec3 hc)) (phiV hD (neg_mem_vec3 ha)) := by
    refine ⟨g, by rw [imU_neg_conj hD hc, hg], ?_⟩
    refine RingHom.ext fun x ↦ ?_
    rw [phiV_neg hD ha, hgα, conj_apply, conj_apply, phiV_neg hD hc]
  rw [classOf_eq hN4 hD hfund (neg_mem_vec3 ha) (neg_mem_vec3 hc) h, e𝔦]
  exact classGroup_mk0_conjIdeal hD0 𝔦

/-- **`[a : c] = [a₀ : c]` iff `φ_a` and `φ_{a₀}` are conjugate under `𝒪ˣ`.** -/
theorem classOf_eq_classOf_iff (hN4 : N % 4 = 1 ∨ N % 4 = 2) (hD : D = -(4 * N : ℤ))
    (hfund : Int.IsFundamentalDiscr D) {a a₀ c : ℤ × ℤ × ℤ} (ha : a ∈ vec3 N)
    (ha₀ : a₀ ∈ vec3 N) (hc : c ∈ vec3 N) :
    classOf hN4 hD hfund a c = classOf hN4 hD hfund a₀ c ↔
      ∃ u ∈ hurwitz.toSubmonoid.units, phiV hD ha = conj u (phiV hD ha₀) := by
  obtain ⟨𝔦₀, h₀, e₀⟩ := classOf_spec hN4 hD hfund ha₀ hc
  constructor
  · intro h
    obtain ⟨𝔦, h𝔦, e𝔦⟩ := classOf_spec hN4 hD hfund ha hc
    rw [e𝔦, e₀] at h
    obtain ⟨x, hx, hxe⟩ := (ClassGroup.mk0_eq_mk0_iff_exists_fraction_ring 𝕂).mp h.symm
    have hmk : FractionalIdeal.mk0 𝕂 𝔦 = spanUnit x hx * FractionalIdeal.mk0 𝕂 𝔦₀ := by
      ext1
      rw [Units.val_mul, coe_spanUnit, FractionalIdeal.coe_mk0, FractionalIdeal.coe_mk0, hxe]
    have h₀' : Acts hurwitz (FractionalIdeal.mk0 𝕂 𝔦) (phiV hD hc) (phiV hD ha₀) := by
      rw [hmk]
      exact Acts.spanUnit_mul h₀ x hx
    exact Acts.unique h₀' h𝔦
  · rintro ⟨u, hu, hφ⟩
    have h' := actsI_conj_units h₀ hu
    rw [← hφ] at h'
    rw [classOf_eq hN4 hD hfund ha hc h', e₀]

/-! ## The fibres of `a ↦ [a : c]` -/

/-- The units of `𝒪` commuting with `φ_a` are `±1`. -/
theorem units_commute_phiV (hN1 : 1 < N) (hD : D = -(4 * N : ℤ))
    (hfund : Int.IsFundamentalDiscr D) {a : ℤ × ℤ × ℤ} (ha : a ∈ vec3 N) (u : B2ˣ)
    (hu : u ∈ hurwitz.toSubmonoid.units)
    (hcomm : ∀ x : 𝕂, (u : B2) * phiV hD ha x = phiV hD ha x * u) :
    (u : B2) = 1 ∨ (u : B2) = -1 := by
  have hD0 : D < 0 := by omega
  have hφ := isOptimal_phiV hD hfund ha
  obtain ⟨y, hy⟩ := centraliser_quadratic hD0 (phiV hD ha) u hcomm
  rw [Submonoid.mem_units_iff] at hu
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at hy
    exact u.ne_zero hy.symm
  have hyi : phiV hD ha y⁻¹ = ↑u⁻¹ := by
    have h1 : (u : B2) * phiV hD ha y⁻¹ = 1 := by
      rw [← hy, ← map_mul, mul_inv_cancel₀ hy0, map_one]
    calc phiV hD ha y⁻¹ = ↑u⁻¹ * ((u : B2) * phiV hD ha y⁻¹) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = ↑u⁻¹ := by rw [h1, mul_one]
  obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff _).mp ((hφ y).mp (hy ▸ hu.1))
  obtain ⟨r', hr'⟩ := (FractionalIdeal.mem_one_iff _).mp ((hφ y⁻¹).mp (hyi ▸ hu.2))
  have hrr : r * r' = 1 := by
    apply IsFractionRing.injective (𝓞 𝕂) 𝕂
    rw [map_mul, hr, hr', mul_inv_cancel₀ hy0, map_one]
  have hval : ∀ v : (𝓞 𝕂)ˣ, (v : 𝓞 𝕂) = r → v = 1 ∨ v = -1 → y = 1 ∨ y = -1 := by
    rintro v hv (rfl | rfl)
    · left; rw [← hr, ← hv]; simp
    · right; rw [← hr, ← hv]; simp
  rcases hval ⟨r, r', hrr, by rw [mul_comm]; exact hrr⟩ rfl
      (units_eq_one_or_neg_one (by omega) hfund _) with h | h
  · left; rw [← hy, h, map_one]
  · right; rw [← hy, h, map_neg, map_one]

/-- The embedding `φ_a` as an element of `Emb`. -/
noncomputable def embV (hD : D = -(4 * N : ℤ)) (hfund : Int.IsFundamentalDiscr D)
    {a : ℤ × ℤ × ℤ} (ha : a ∈ vec3 N) : Emb (𝓞 𝕂) 𝕂 hurwitz :=
  ⟨phiV hD ha, isOptimal_phiV hD hfund ha⟩

theorem neg_one_mem_units : (-1 : B2ˣ) ∈ hurwitz.toSubmonoid.units := by
  rw [Submonoid.mem_units_iff]
  simp only [Units.val_neg, Units.val_one, inv_neg, inv_one]
  exact ⟨hurwitz.neg_mem hurwitz.one_mem, hurwitz.neg_mem hurwitz.one_mem⟩

/-- **The stabiliser of `φ_a` in `𝒪ˣ` is `±1`.** -/
theorem card_stabilizer_embV (hN1 : 1 < N) (hD : D = -(4 * N : ℤ))
    (hfund : Int.IsFundamentalDiscr D) {a : ℤ × ℤ × ℤ} (ha : a ∈ vec3 N) :
    Nat.card (MulAction.stabilizer hurwitz.toSubmonoid.units (embV hD hfund ha)) = 2 := by
  let sm : MulAction.stabilizer hurwitz.toSubmonoid.units (embV hD hfund ha) :=
    ⟨⟨-1, neg_one_mem_units⟩, (mem_stabilizer_iff_commute _ _).mpr fun x ↦ by simp⟩
  rw [Nat.card_eq_two_iff]
  refine ⟨1, sm, ?_, ?_⟩
  · intro h
    have h1 := congrArg (fun s : MulAction.stabilizer hurwitz.toSubmonoid.units
      (embV hD hfund ha) ↦ ((((s : hurwitz.toSubmonoid.units) : B2ˣ) : B2)).re) h
    simp [sm] at h1
    norm_num at h1
  · ext ⟨⟨u, hu⟩, hs⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    rcases units_commute_phiV hN1 hD hfund ha u hu
      ((mem_stabilizer_iff_commute (embV hD hfund ha) ⟨u, hu⟩).mp hs) with h | h
    · left
      exact Subtype.ext (Subtype.ext (Units.ext h))
    · right
      exact Subtype.ext (Subtype.ext (Units.ext (by simpa [sm] using h)))

/-- **The `𝒪ˣ`-orbit of `φ_a` has `12` elements.** -/
theorem card_orbit_embV (hN1 : 1 < N) (hD : D = -(4 * N : ℤ))
    (hfund : Int.IsFundamentalDiscr D) {a : ℤ × ℤ × ℤ} (ha : a ∈ vec3 N) :
    Nat.card (MulAction.orbit hurwitz.toSubmonoid.units (embV hD hfund ha)) = 12 := by
  have h := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup hurwitz.toSubmonoid.units
    (embV hD hfund ha))
  rw [Nat.card_prod, card_stabilizer_embV hN1 hD hfund ha] at h
  have h24 : Nat.card hurwitz.toSubmonoid.units = 24 := TauTrack.S73.HurwitzCount.card_units
  omega

/-- **The fibre of `a ↦ [a : c]` through `a₀` is the `𝒪ˣ`-orbit of `φ_{a₀}`.** -/
noncomputable def fiberEquivOrbit (hN1 : 1 < N) (hN4 : N % 4 = 1 ∨ N % 4 = 2)
    (hD : D = -(4 * N : ℤ)) (hfund : Int.IsFundamentalDiscr D) {a₀ c : ℤ × ℤ × ℤ}
    (ha₀ : a₀ ∈ vec3 N) (hc : c ∈ vec3 N) :
    {a : ℤ × ℤ × ℤ // a ∈ vec3 N ∧ classOf hN4 hD hfund a c = classOf hN4 hD hfund a₀ c} ≃
      MulAction.orbit hurwitz.toSubmonoid.units (embV hD hfund ha₀) := by
  refine Equiv.ofBijective (fun a ↦ ⟨embV hD hfund a.2.1, ?_⟩) ⟨?_, ?_⟩
  · obtain ⟨u, hu, h⟩ := (classOf_eq_classOf_iff hN4 hD hfund a.2.1 ha₀ hc).mp a.2.2
    exact MulAction.mem_orbit_iff.mpr ⟨⟨u, hu⟩, Subtype.ext (by rw [smul_val]; exact h.symm)⟩
  · rintro ⟨a, ha, _⟩ ⟨a', ha', _⟩ h
    have h1 := congrArg (fun e : MulAction.orbit hurwitz.toSubmonoid.units
      (embV hD hfund ha₀) ↦ (e : Emb (𝓞 𝕂) 𝕂 hurwitz).1 ⟨0, 1 / 2⟩) h
    simp only [embV, phiV_half] at h1
    exact Subtype.ext (pureQ_injective h1)
  · rintro ⟨ψ, hψ⟩
    obtain ⟨⟨u, hu⟩, hgu⟩ := MulAction.mem_orbit_iff.mp hψ
    obtain ⟨a, ha, hψa⟩ := exists_vec3_of_isOptimal (by omega) hD hfund ψ.2
    refine ⟨⟨a, ha, (classOf_eq_classOf_iff hN4 hD hfund ha ha₀ hc).mpr ⟨u, hu, ?_⟩⟩, ?_⟩
    · rw [← hψa, ← hgu, smul_val]
      rfl
    · exact Subtype.ext (Subtype.ext hψa.symm)

open Classical in
/-- **Every class is `[a : c]` for exactly `12` vectors `a`.** -/
theorem card_fiber_classOf (hN1 : 1 < N) (hN4 : N % 4 = 1 ∨ N % 4 = 2)
    (hD : D = -(4 * N : ℤ)) (hfund : Int.IsFundamentalDiscr D) {c : ℤ × ℤ × ℤ}
    (hc : c ∈ vec3 N) (X : ClassGroup (𝓞 𝕂)) :
    ((vec3 N).filter (fun a ↦ classOf hN4 hD hfund a c = X)).card = 12 := by
  classical
  obtain ⟨𝔦, rfl⟩ := ClassGroup.mk0_surjective X
  obtain ⟨ψ, hψ, hψopt⟩ := Acts.exists (principalImages_of_classNumberOne classNumberOne)
    (isOptimal_phiV hD hfund hc) (FractionalIdeal.mk0 𝕂 𝔦)
  obtain ⟨a₀, ha₀, rfl⟩ := exists_vec3_of_isOptimal (by omega) hD hfund hψopt
  have e₀ : classOf hN4 hD hfund a₀ c = ClassGroup.mk0 𝔦 := classOf_eq hN4 hD hfund ha₀ hc hψ
  rw [← e₀, ← card_orbit_embV hN1 hD hfund ha₀,
    ← Nat.card_congr (fiberEquivOrbit hN1 hN4 hD hfund ha₀ hc), ← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun a ↦ by simp [Finset.mem_filter])

/-- **`Σ_{a ∈ E(N)} f([a : c]) = 12·Σ_X f(X)`.** -/
theorem sum_classOf {M : Type*} [AddCommMonoid M] (hN1 : 1 < N) (hN4 : N % 4 = 1 ∨ N % 4 = 2)
    (hD : D = -(4 * N : ℤ)) (hfund : Int.IsFundamentalDiscr D) {c : ℤ × ℤ × ℤ}
    (hc : c ∈ vec3 N) (f : ClassGroup (𝓞 𝕂) → M) :
    ∑ a ∈ vec3 N, f (classOf hN4 hD hfund a c) = 12 • ∑ X, f X := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun a ↦ classOf hN4 hD hfund a c)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _), Finset.smul_sum]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  rw [Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2], Finset.sum_const,
    card_fiber_classOf hN1 hN4 hD hfund hc X]

end Field

end TauTrack.GrossZagier.TunnellClasses
