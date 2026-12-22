
import TauTrack.GrossZagier.TunnellClassesHurwitzGlueLocal

set_option maxHeartbeats 1600000


/-!
For an odd prime `p ∥ N` and a pure `α ∈ 𝒪` of norm `N`, the set
`V_p(α) = {t ∈ 𝒪 : nrd t = p, αt ∈ p𝒪}` is `ḡ·𝒪ˣ` for one `g` of norm `p` (class number one of
the Hurwitz order, applied to the left ideal `𝒪α + 𝒪p`). The map

  `ι(α, β, y₊, y₋; t, s) = (t̄αt/p, s̄βs/p, t̄y₊s/p, t̄y₋s/p; t̄, s̄)`

is an involution of the quadruples of intertwiners decorated by `t ∈ V_p(α)`, `s ∈ V_p(β)`; it
keeps `α(y₊ + y₋) ∈ q𝒪` for every prime `q ≠ p` and exchanges `α(y₊ + y₋) ∈ p𝒪` with
`α(y₊ − y₋) ∈ p𝒪` (`docs/TUNNELL-CLASSES-1-2.md` §11.3 step 4, §11.4 item 3). Counting
the decorations, the two halves have the same size (`ncard_flip`).
-/

open Quaternion

namespace TauTrack.GrossZagier.TunnellClasses

open TauTrack.GrossZagier TauTrack.GrossZagier.TunnellQuaternions
open TauTrack.S73.HurwitzEmbeddings TauTrack.S73.HurwitzClassOne
open TauTrack.S73.OptimalEmbeddingsPic

/-! ## The kernel lemma and the sets `V_p(α)` -/

section Kernel

variable {p : ℕ} [hp : Fact p.Prime]

theorem nrd_smul (r : ℚ) (x : B2) : nrd (r • x) = r ^ 2 * nrd x := by
  simp [nrd]; ring

theorem star_mem' {x : B2} (hx : x ∈ hurwitz) : star x ∈ hurwitz :=
  TauTrack.S73.HurwitzOrbits.star_mem hx

theorem mul_star_eq_smul (q : B2) : q * star q = nrd q • (1 : B2) := by
  ext <;> simp [nrd] <;> ring

theorem star_mul_eq_smul (q : B2) : star q * q = nrd q • (1 : B2) := by
  ext <;> simp [nrd] <;> ring

theorem smul_one_mem (n : ℕ) : (n : ℚ) • (1 : B2) ∈ hurwitz := by
  rw [Nat.cast_smul_eq_nsmul]; exact hurwitz.nsmul_mem hurwitz.one_mem n

theorem p_ne_zero_q : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero

/-- `αt = p·w` gives `α = w t̄`. -/
theorem eq_mul_star_of_hdvd {α t : B2} (htp : nrd t = p) :
    α = ((p : ℚ)⁻¹ • (α * t)) * star t := by
  rw [smul_mul_assoc, mul_assoc, mul_star_eq_nrd, htp, QuaternionAlgebra.mul_coe_eq_smul,
    smul_smul, inv_mul_cancel₀ p_ne_zero_q, one_smul]

/-- **The kernel lemma**: `αt ∈ p𝒪`, `nrd t = p`, `nrd α = pM` with `p ∤ M`: `αv ∈ p𝒪` forces
`t̄v ∈ p𝒪`. -/
theorem hdvd_star_mul {α t v : B2} (ht : t ∈ hurwitz) (hv : v ∈ hurwitz) {M : ℤ}
    (hαN : nrd α = p * M) (hpM : ¬ (p : ℤ) ∣ M) (htp : nrd t = p)
    (hαt : HDvd p (α * t)) (hαv : HDvd p (α * v)) : HDvd p (star t * v) := by
  set w := (p : ℚ)⁻¹ • (α * t) with hw
  have hw0 : w ∈ hurwitz := hαt
  have hαw : α = w * star t := eq_mul_star_of_hdvd htp
  have hnw : nrd w = M := by
    rw [hw, nrd_smul, TauTrack.S73.QuaternionOrders.nrd_mul, hαN, htp]
    field_simp [p_ne_zero_q (p := p)]
  have h1 := hαv.mul_left (star_mem' hw0)
  rw [hαw, mul_assoc, ← mul_assoc (star w), TauTrack.S73.QuaternionOrders.star_mul_eq_nrd, hnw,
    QuaternionAlgebra.coe_mul_eq_smul] at h1
  exact HDvd.of_zsmul (isCoprime_of_not_dvd hpM) (hurwitz.mul_mem (star_mem' ht) hv) h1

/-- `V_p(α)`: the `t ∈ 𝒪` of norm `p` with `αt ∈ p𝒪`. -/
def Vp (p : ℕ) (α : B2) : Set B2 := {t | t ∈ hurwitz ∧ nrd t = p ∧ HDvd p (α * t)}

/-- The units of the Hurwitz order. -/
def U1 : Set B2 := {u | u ∈ hurwitz ∧ nrd u = 1}

theorem U1_finite : U1.Finite := by
  have := TauTrack.S73.HurwitzCount.finite_nrd_eq 1
  simpa [U1] using this

theorem U1_ncard_pos : 0 < U1.ncard :=
  (Set.ncard_pos U1_finite).mpr ⟨1, hurwitz.one_mem, by simp⟩

/-- The left ideal `𝒪α + 𝒪p` of the Hurwitz order. -/
def leftIdeal (α : B2) (p : ℕ) : Submodule ℤ B2 :=
  om hurwitz * Submodule.span ℤ {α} ⊔ om hurwitz * Submodule.span ℤ {((p : ℚ) • (1 : B2))}

omit hp in
theorem leftIdeal_le {α : B2} (hα : α ∈ hurwitz) : leftIdeal α p ≤ om hurwitz := by
  have hp0 : ((p : ℚ) • (1 : B2)) ∈ hurwitz := smul_one_mem p
  have key : ∀ z ∈ hurwitz, om hurwitz * Submodule.span ℤ {z} ≤ om hurwitz := by
    intro z hz
    rw [Submodule.mul_le]
    intro m hm n hn
    obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp hn
    rw [mul_smul_comm]
    exact hurwitz.zsmul_mem (hurwitz.mul_mem hm hz) k
  exact sup_le (key α hα) (key _ hp0)

/-- **The generator of `𝒪α + 𝒪p`** (class number one): `V_p(α) = ḡ·𝒪ˣ` with `nrd g = p`. -/
theorem exists_gen_Vp {α : B2} (hα : α ∈ hurwitz) {M : ℤ}
    (hαα : α * α = ((-(p * M) : ℤ) : ℚ) • (1 : B2)) (hαN : nrd α = p * M) (hpM : ¬ (p : ℤ) ∣ M)
    (hαp : ¬ HDvd p α) :
    ∃ g ∈ hurwitz, nrd g = p ∧ ∀ t, t ∈ Vp p α ↔ ∃ u ∈ U1, t = star g * u := by
  have hp0 := p_ne_zero_q (p := p)
  have hIle := leftIdeal_le (p := p) hα
  have hαI : α ∈ leftIdeal α p := Submodule.mem_sup_left (self_mem_om_mul_span hurwitz α)
  have hpI : ((p : ℚ) • (1 : B2)) ∈ leftIdeal α p :=
    Submodule.mem_sup_right (self_mem_om_mul_span hurwitz _)
  have hmul : om hurwitz * leftIdeal α p ≤ leftIdeal α p := by
    rw [leftIdeal, Submodule.mul_sup, ← mul_assoc, ← mul_assoc, om_mul_om]
  have hne : leftIdeal α p ≠ ⊥ := by
    intro h
    have h' : ((p : ℚ) • (1 : B2)) ∈ (⊥ : Submodule ℤ B2) := h ▸ hpI
    rw [Submodule.mem_bot] at h'
    exact hp0 (by simpa using congrArg QuaternionAlgebra.re h')
  obtain ⟨γ, hγ⟩ := classNumberOne (leftIdeal α p) hmul hne 1 (fun x hx ↦ by simpa using hIle hx)
  set g : B2 := (γ : B2) with hgdef
  have hgI : g ∈ leftIdeal α p := hγ ▸ self_mem_om_mul_span hurwitz g
  have hg0 : g ∈ hurwitz := hIle hgI
  obtain ⟨o₃, ho₃, hαg⟩ := mem_om_mul_span.mp (hγ ▸ hαI : α ∈ om hurwitz * Submodule.span ℤ {g})
  obtain ⟨o₄, ho₄, hpg⟩ :=
    mem_om_mul_span.mp (hγ ▸ hpI : ((p : ℚ) • (1 : B2)) ∈ om hurwitz * Submodule.span ℤ {g})
  obtain ⟨u₁, hu₁, u₂, hu₂, hg⟩ := Submodule.mem_sup.mp hgI
  obtain ⟨o₁, ho₁, rfl⟩ := mem_om_mul_span.mp hu₁
  obtain ⟨o₂, ho₂, rfl⟩ := mem_om_mul_span.mp hu₂
  obtain ⟨k, hk⟩ := exists_nrd_eq_nat hg0
  obtain ⟨k3, hk3⟩ := exists_nrd_eq_nat ho₃
  obtain ⟨k4, hk4⟩ := exists_nrd_eq_nat ho₄
  have e3 : ((k3 * k : ℕ) : ℤ) = p * M := by
    have h := congrArg nrd hαg
    rw [TauTrack.S73.QuaternionOrders.nrd_mul, hk3, hk, hαN] at h
    exact_mod_cast h
  have e4 : k4 * k = p ^ 2 := by
    have h := congrArg nrd hpg
    rw [TauTrack.S73.QuaternionOrders.nrd_mul, hk4, hk, nrd_smul,
      TauTrack.S73.QuaternionOrders.nrd_one, mul_one] at h
    exact_mod_cast h
  obtain ⟨i, hi, hki⟩ := (Nat.dvd_prime_pow hp.out).mp (Dvd.intro_left _ e4)
  have hgα : HDvd p (g * α) := by
    have : g * α = (p : ℚ) • ((((-M : ℤ) : ℚ)) • o₁ + o₂ * α) := by
      rw [← hg, add_mul, mul_assoc, hαα, mul_assoc]
      simp only [mul_smul_comm, smul_mul_assoc, one_mul, mul_one]
      push_cast
      module
    rw [this]
    refine hdvd_smul_self p (hurwitz.add_mem ?_ (hurwitz.mul_mem ho₂ hα))
    rw [Int.cast_smul_eq_zsmul ℚ]
    exact hurwitz.zsmul_mem ho₁ _
  have hkp : k = p := by
    interval_cases i
    · exfalso
      simp only [pow_zero] at hki
      have h1 := hgα.mul_left (star_mem' hg0)
      rw [← mul_assoc, star_mul_eq_smul, hk, hki] at h1
      simp only [Nat.cast_one, one_smul, one_mul] at h1
      exact hαp h1
    · simpa using hki
    · exfalso
      apply hpM
      have h1 : (p : ℤ) * M = p * (k3 * p) := by rw [← e3, hki]; push_cast; ring
      exact ⟨k3, by rw [mul_left_cancel₀ (by exact_mod_cast hp.out.ne_zero) h1]; ring⟩
  have hgp : nrd g = p := by rw [hk, hkp]
  refine ⟨g, hg0, hgp, fun t ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨ht, htp, hαt⟩
    set w := (p : ℚ)⁻¹ • (α * t) with hw
    have hw0 : w ∈ hurwitz := hαt
    have hαw : α = w * star t := eq_mul_star_of_hdvd htp
    have hpt : ((p : ℚ) • (1 : B2)) = t * star t := by rw [mul_star_eq_smul, htp]
    set o := o₁ * w + o₂ * t with ho
    have hgo : g = o * star t := by
      rw [← hg, ho, add_mul, hpt, mul_assoc, mul_assoc]
      conv_lhs => rw [hαw]
    have hno : nrd o = 1 := by
      have h := congrArg nrd hgo
      rw [TauTrack.S73.QuaternionOrders.nrd_mul, TauTrack.S73.HurwitzOrbits.nrd_star, htp,
        hgp] at h
      field_simp at h
      linarith
    refine ⟨o, ⟨hurwitz.add_mem (hurwitz.mul_mem ho₁ hw0) (hurwitz.mul_mem ho₂ ht), hno⟩, ?_⟩
    rw [hgo, star_mul, star_star, mul_assoc, star_mul_eq_smul, hno, one_smul, mul_one]
  · rintro ⟨u, ⟨hu, hnu⟩, rfl⟩
    refine ⟨hurwitz.mul_mem (star_mem' hg0) hu, ?_, ?_⟩
    · rw [TauTrack.S73.QuaternionOrders.nrd_mul, TauTrack.S73.HurwitzOrbits.nrd_star, hgp, hnu,
        mul_one]
    · have : α * (star g * u) = (p : ℚ) • (o₃ * u) := by
        rw [← hαg, mul_assoc, ← mul_assoc g, mul_star_eq_smul, hgp, smul_mul_assoc, one_mul,
          mul_smul_comm]
      rw [this]
      exact hdvd_smul_self p (hurwitz.mul_mem ho₃ hu)

end Kernel

/-! ## The involution `ι` -/

section Involution

variable {p : ℕ} [hp : Fact p.Prime]

/-- Quadruples `(α, β, y₊, y₋)`. -/
abbrev Q4 := B2 × B2 × B2 × B2

/-- The pure quaternions `φ_a`, `a ∈ ℤ³`, `|a|² = N`. -/
def PV (N : ℕ) : Set B2 := {α | ∃ a ∈ vec3 N, α = pureQ a.1 a.2.1 a.2.2}

/-- The quadruples of intertwiners: `α, β ∈ PV N`, `y₊ ∈ Hom(α, β)` of norm `k₊`,
`y₋ ∈ Hom(−α, β)` of norm `k₋`. -/
def XSet (N kp km : ℕ) : Set Q4 :=
  {x | x.1 ∈ PV N ∧ x.2.1 ∈ PV N ∧ x.2.2.1 ∈ homSet x.1 x.2.1 kp ∧
    x.2.2.2 ∈ homSet (-x.1) x.2.1 km}

/-- `α(y₊ + y₋) ∈ q𝒪`. -/
def sgn (q : ℕ) (x : Q4) : Prop := HDvd q (x.1 * (x.2.2.1 + x.2.2.2))

/-- The quadruples decorated by `t ∈ V_p(α)`, `s ∈ V_p(β)`. -/
def EBase (p N kp km : ℕ) : Set (Q4 × B2 × B2) :=
  {e | e.1 ∈ XSet N kp km ∧ e.2.1 ∈ Vp p e.1.1 ∧ e.2.2 ∈ Vp p e.1.2.1}

/-- `ι(α, β, y₊, y₋; t, s) = (t̄αt/p, s̄βs/p, t̄y₊s/p, t̄y₋s/p; t̄, s̄)`. -/
noncomputable def iota (p : ℕ) (e : Q4 × B2 × B2) : Q4 × B2 × B2 :=
  (((p : ℚ)⁻¹ • (star e.2.1 * e.1.1 * e.2.1), (p : ℚ)⁻¹ • (star e.2.2 * e.1.2.1 * e.2.2),
    (p : ℚ)⁻¹ • (star e.2.1 * e.1.2.2.1 * e.2.2), (p : ℚ)⁻¹ • (star e.2.1 * e.1.2.2.2 * e.2.2)),
    star e.2.1, star e.2.2)

theorem sandwich_inv {t s : B2} (ht : nrd t = p) (hs : nrd s = p) (x : B2) :
    (p : ℚ)⁻¹ • (t * ((p : ℚ)⁻¹ • (star t * x * s)) * star s) = x := by
  have h : t * (star t * x * s) * star s = (p : ℚ) • ((p : ℚ) • x) := by
    rw [show t * (star t * x * s) * star s = (t * star t) * x * (s * star s) by noncomm_ring,
      mul_star_eq_smul, mul_star_eq_smul, ht, hs]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  rw [mul_smul_comm, smul_mul_assoc, h]
  have := p_ne_zero_q (p := p)
  match_scalars
  field_simp

theorem mul_iota {t : B2} (ht : nrd t = p) (α s z : B2) :
    ((p : ℚ)⁻¹ • (star t * α * t)) * ((p : ℚ)⁻¹ • (star t * z * s)) =
      (p : ℚ)⁻¹ • (star t * (α * z) * s) := by
  have h : star t * α * t * (star t * z * s) = (p : ℚ) • (star t * (α * z) * s) := by
    rw [show star t * α * t * (star t * z * s) = star t * α * (t * star t) * z * s by
      noncomm_ring, mul_star_eq_smul, ht]
    simp only [smul_mul_assoc, mul_smul_comm, mul_one, mul_assoc]
  rw [smul_mul_assoc, mul_smul_comm, h]
  have := p_ne_zero_q (p := p)
  match_scalars
  field_simp

theorem iota_mul {t s : B2} (hs : nrd s = p) (y β : B2) :
    ((p : ℚ)⁻¹ • (star t * y * s)) * ((p : ℚ)⁻¹ • (star s * β * s)) =
      (p : ℚ)⁻¹ • (star t * (y * β) * s) := by
  have h : star t * y * s * (star s * β * s) = (p : ℚ) • (star t * (y * β) * s) := by
    rw [show star t * y * s * (star s * β * s) = star t * y * (s * star s) * β * s by
      noncomm_ring, mul_star_eq_smul, hs]
    simp only [smul_mul_assoc, mul_smul_comm, mul_one, mul_assoc]
  rw [smul_mul_assoc, mul_smul_comm, h]
  have := p_ne_zero_q (p := p)
  match_scalars
  field_simp

theorem nrd_iota {t s : B2} (ht : nrd t = p) (hs : nrd s = p) (x : B2) :
    nrd ((p : ℚ)⁻¹ • (star t * x * s)) = nrd x := by
  rw [nrd_smul, TauTrack.S73.QuaternionOrders.nrd_mul, TauTrack.S73.QuaternionOrders.nrd_mul,
    TauTrack.S73.HurwitzOrbits.nrd_star, ht, hs]
  have := p_ne_zero_q (p := p)
  field_simp

/-- Facts about `α ∈ PV N`. -/
theorem PV.facts {N : ℕ} {α : B2} (hα : α ∈ PV N) :
    α ∈ hurwitz ∧ nrd α = N ∧ star α = -α ∧ α * α = ((-(N : ℤ) : ℤ) : ℚ) • (1 : B2) := by
  obtain ⟨a, ha, rfl⟩ := hα
  rw [mem_vec3] at ha
  have ha' : (a.1 : ℚ) ^ 2 + (a.2.1 : ℚ) ^ 2 + (a.2.2 : ℚ) ^ 2 = N := by exact_mod_cast ha
  refine ⟨pureQ_mem _ _ _, ?_, star_pureQ _ _ _, ?_⟩
  · rw [nrd_pureQ']; push_cast; exact ha'
  · ext <;> simp [pureQ] <;> first | ring1 | linear_combination -ha'

theorem PV.exists_eq {N : ℕ} {α : B2} (hα : α ∈ PV N) :
    ∃ a : ℤ × ℤ × ℤ, a.1 ^ 2 + a.2.1 ^ 2 + a.2.2 ^ 2 = N ∧ α = pureQ a.1 a.2.1 a.2.2 := by
  obtain ⟨a, ha, rfl⟩ := hα
  exact ⟨a, mem_vec3.mp ha, rfl⟩

/-- `αy ∈ q𝒪` forces `q² ∣ nrd α`. -/
theorem sq_dvd_of_hdvd {q : ℕ} (hq : q ≠ 0) {α : B2} {N : ℤ} (hN : nrd α = N) (h : HDvd q α) :
    (q : ℤ) ^ 2 ∣ N := by
  obtain ⟨k, hk⟩ := nrd_int_of_mem h
  rw [nrd_smul, hN] at hk
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  refine ⟨k, ?_⟩
  have : (N : ℚ) = (q : ℚ) ^ 2 * k := by
    rw [← hk]; field_simp
  exact_mod_cast this

/-- The conjugate `t̄αt/p` of `α ∈ PV N` by `t ∈ V_p(α)` lies in `PV N`. -/
theorem conj_mem_PV {N : ℕ} {α t : B2} (hα : α ∈ PV N) (ht : t ∈ Vp p α) :
    (p : ℚ)⁻¹ • (star t * α * t) ∈ PV N := by
  obtain ⟨ht0, htp, hαt⟩ := ht
  obtain ⟨-, hαN, hαs, -⟩ := PV.facts hα
  have hmem : (p : ℚ)⁻¹ • (star t * α * t) ∈ hurwitz := by
    rw [mul_assoc, ← mul_smul_comm]
    exact hurwitz.mul_mem (star_mem' ht0) hαt
  have hstar : star ((p : ℚ)⁻¹ • (star t * α * t)) = -((p : ℚ)⁻¹ • (star t * α * t)) := by
    rw [Quaternion.star_smul, star_mul, star_mul, star_star, hαs]
    simp [mul_assoc]
  have hre : ((p : ℚ)⁻¹ • (star t * α * t)).re = 0 := by
    have h := congrArg QuaternionAlgebra.re hstar
    simp only [QuaternionAlgebra.re_star, zero_mul, add_zero, QuaternionAlgebra.re_neg] at h
    linarith
  obtain ⟨v, hv⟩ := pure_int_of_mem hmem hre
  refine ⟨v, ?_, hv⟩
  rw [mem_vec3]
  have h := nrd_iota htp htp α
  rw [hv, nrd_pureQ', hαN] at h
  exact_mod_cast h

/-- `t̄` lies in `V_p(t̄αt/p)`. -/
theorem star_mem_Vp {N : ℕ} {M : ℤ} (hNM : (N : ℤ) = p * M) (hpM : ¬ (p : ℤ) ∣ M) {α t : B2}
    (hα : α ∈ PV N) (ht : t ∈ Vp p α) : star t ∈ Vp p ((p : ℚ)⁻¹ • (star t * α * t)) := by
  obtain ⟨ht0, htp, hαt⟩ := ht
  obtain ⟨hα0, hαN, -, hαα⟩ := PV.facts hα
  refine ⟨star_mem' ht0, by rw [TauTrack.S73.HurwitzOrbits.nrd_star, htp], ?_⟩
  have h1 : (p : ℚ)⁻¹ • (star t * α * t) * star t = star t * α := by
    rw [smul_mul_assoc, mul_assoc, mul_star_eq_smul, htp, mul_smul_comm, mul_one, smul_smul,
      inv_mul_cancel₀ p_ne_zero_q, one_smul]
  rw [h1]
  refine hdvd_star_mul ht0 hα0 (M := M) (by rw [hαN]; exact_mod_cast hNM) hpM htp hαt ?_
  rw [hαα, hNM]
  have : (((-((p : ℤ) * M) : ℤ) : ℚ) • (1 : B2)) = ((p : ℚ)) • ((((-M) : ℤ) : ℚ) • (1 : B2)) := by
    rw [smul_smul]; push_cast; ring_nf
  rw [this]
  refine hdvd_smul_self p ?_
  rw [Int.cast_smul_eq_zsmul ℚ]
  exact hurwitz.zsmul_mem hurwitz.one_mem _

end Involution

section Iota

variable {p : ℕ} [hp : Fact p.Prime] {N kp km : ℕ} {M : ℤ}

omit hp in
theorem nrd_of_EBase {e : Q4 × B2 × B2} (he : e ∈ EBase p N kp km) :
    nrd e.2.1 = p ∧ nrd e.2.2 = p :=
  ⟨he.2.1.2.1, he.2.2.2.1⟩

theorem iota_iota {e : Q4 × B2 × B2} (ht : nrd e.2.1 = p) (hs : nrd e.2.2 = p) :
    iota p (iota p e) = e := by
  obtain ⟨⟨α, β, yp, ym⟩, t, s⟩ := e
  simp only [iota, star_star] at ht hs ⊢
  rw [sandwich_inv ht ht, sandwich_inv hs hs, sandwich_inv ht hs, sandwich_inv ht hs]

theorem neg_mul_eq_iff {α y β : B2} : -α * y = y * β ↔ α * y = -(y * β) := by
  rw [neg_mul, neg_eq_iff_eq_neg]

/-- `ι` maps decorated quadruples to decorated quadruples. -/
theorem iota_mem (hNM : (N : ℤ) = p * M) (hpM : ¬ (p : ℤ) ∣ M) {e : Q4 × B2 × B2}
    (he : e ∈ EBase p N kp km) : iota p e ∈ EBase p N kp km := by
  obtain ⟨⟨α, β, yp, ym⟩, t, s⟩ := e
  obtain ⟨⟨hα, hβ, ⟨hyp0, hypn, hyp⟩, ⟨hym0, hymn, hym⟩⟩, ht, hs⟩ := he
  obtain ⟨ht0, htp, hαt⟩ := ht
  obtain ⟨hs0, hsp, hβs⟩ := hs
  obtain ⟨-, hαN, -, -⟩ := PV.facts hα
  have hαN' : nrd α = p * M := by rw [hαN]; exact_mod_cast hNM
  have hαym : α * ym = -(ym * β) := neg_mul_eq_iff.mp hym
  have hyp' : (p : ℚ)⁻¹ • (star t * yp * s) ∈ hurwitz := by
    have h : HDvd p (star t * (yp * s)) :=
      hdvd_star_mul ht0 (hurwitz.mul_mem hyp0 hs0) hαN' hpM htp hαt
        (by rw [← mul_assoc, hyp, mul_assoc]; exact hβs.mul_left hyp0)
    rw [mul_assoc]; exact h
  have hym' : (p : ℚ)⁻¹ • (star t * ym * s) ∈ hurwitz := by
    have h : HDvd p (star t * (ym * s)) :=
      hdvd_star_mul ht0 (hurwitz.mul_mem hym0 hs0) hαN' hpM htp hαt
        (by rw [← mul_assoc, hαym, neg_mul, mul_assoc]; exact (hβs.mul_left hym0).neg)
    rw [mul_assoc]; exact h
  refine ⟨⟨conj_mem_PV hα ⟨ht0, htp, hαt⟩, conj_mem_PV hβ ⟨hs0, hsp, hβs⟩,
    ⟨hyp', ?_, ?_⟩, ⟨hym', ?_, ?_⟩⟩,
    star_mem_Vp hNM hpM hα ⟨ht0, htp, hαt⟩, star_mem_Vp hNM hpM hβ ⟨hs0, hsp, hβs⟩⟩
  · show nrd ((p : ℚ)⁻¹ • (star t * yp * s)) = kp
    rw [nrd_iota htp hsp, hypn]
  · show (p : ℚ)⁻¹ • (star t * α * t) * ((p : ℚ)⁻¹ • (star t * yp * s)) =
      (p : ℚ)⁻¹ • (star t * yp * s) * ((p : ℚ)⁻¹ • (star s * β * s))
    rw [mul_iota htp, iota_mul hsp, hyp]
  · show nrd ((p : ℚ)⁻¹ • (star t * ym * s)) = km
    rw [nrd_iota htp hsp, hymn]
  · show -((p : ℚ)⁻¹ • (star t * α * t)) * ((p : ℚ)⁻¹ • (star t * ym * s)) =
      (p : ℚ)⁻¹ • (star t * ym * s) * ((p : ℚ)⁻¹ • (star s * β * s))
    rw [neg_mul, mul_iota htp, iota_mul hsp, hαym, mul_neg, neg_mul, smul_neg, neg_neg]

omit hp in
theorem iota_add_sub (t s y y' : B2) :
    (p : ℚ)⁻¹ • (star t * y * s) + (p : ℚ)⁻¹ • (star t * y' * s) =
      (p : ℚ)⁻¹ • (star t * (y + y') * s) ∧
    (p : ℚ)⁻¹ • (star t * y * s) - (p : ℚ)⁻¹ • (star t * y' * s) =
      (p : ℚ)⁻¹ • (star t * (y - y') * s) := by
  constructor
  · rw [mul_add, add_mul, smul_add]
  · rw [mul_sub, sub_mul, smul_sub]

theorem iota_sgn_eq {e : Q4 × B2 × B2} (ht : nrd e.2.1 = p) :
    (iota p e).1.1 * ((iota p e).1.2.2.1 + (iota p e).1.2.2.2) =
      (p : ℚ)⁻¹ • (star e.2.1 * (e.1.1 * (e.1.2.2.1 + e.1.2.2.2)) * e.2.2) := by
  simp only [iota]
  rw [(iota_add_sub _ _ _ _).1, mul_iota ht]

theorem iota_sgn_sub_eq {e : Q4 × B2 × B2} (ht : nrd e.2.1 = p) :
    (iota p e).1.1 * ((iota p e).1.2.2.1 - (iota p e).1.2.2.2) =
      (p : ℚ)⁻¹ • (star e.2.1 * (e.1.1 * (e.1.2.2.1 - e.1.2.2.2)) * e.2.2) := by
  simp only [iota]
  rw [(iota_add_sub _ _ _ _).2, mul_iota ht]

/-- `ι` keeps `α(y₊ + y₋) ∈ q𝒪` for `q` prime to `p`. -/
theorem sgn_iota_of_coprime (hNM : (N : ℤ) = p * M) (hpM : ¬ (p : ℤ) ∣ M) {q : ℕ}
    (hpq : Nat.Coprime p q) {e : Q4 × B2 × B2} (he : e ∈ EBase p N kp km) (h : sgn q e.1) :
    sgn q (iota p e).1 := by
  obtain ⟨⟨hα', -, ⟨hyp', -⟩, ⟨hym', -⟩⟩, -⟩ := iota_mem hNM hpM he
  have hz := hurwitz.mul_mem (PV.facts hα').1 (hurwitz.add_mem hyp' hym')
  have ht := he.2.1
  have hs := he.2.2
  unfold sgn
  rw [iota_sgn_eq ht.2.1] at hz ⊢
  refine HDvd.of_zsmul (r := p) (Nat.isCoprime_iff_coprime.mpr hpq) hz ?_
  rw [Int.cast_natCast, smul_smul, mul_inv_cancel₀ p_ne_zero_q, one_smul]
  exact (h.mul_left (star_mem' ht.1)).mul_right hs.1

theorem sgn_iota_iff_of_coprime (hNM : (N : ℤ) = p * M) (hpM : ¬ (p : ℤ) ∣ M) {q : ℕ}
    (hpq : Nat.Coprime p q) {e : Q4 × B2 × B2} (he : e ∈ EBase p N kp km) :
    sgn q (iota p e).1 ↔ sgn q e.1 := by
  refine ⟨fun h ↦ ?_, sgn_iota_of_coprime hNM hpM hpq he⟩
  have h' := sgn_iota_of_coprime hNM hpM hpq (iota_mem hNM hpM he) h
  rwa [iota_iota (nrd_of_EBase he).1 (nrd_of_EBase he).2] at h'

/-- **The transfer at `p`**: `αz ∈ p𝒪` and `αz* = zβ` give `α'z*' ∈ p𝒪`. -/
theorem hdvd_iota_of (hNM : (N : ℤ) = p * M) (hpM : ¬ (p : ℤ) ∣ M) {e : Q4 × B2 × B2}
    (he : e ∈ EBase p N kp km) {z zs : B2} (hz0 : z ∈ hurwitz) (hzs : e.1.1 * zs = z * e.1.2.1)
    (h : HDvd p (e.1.1 * z)) :
    HDvd p ((p : ℚ)⁻¹ • (star e.2.1 * (e.1.1 * zs) * e.2.2)) := by
  obtain ⟨⟨hα, -, -, -⟩, ⟨ht0, htp, hαt⟩, ⟨-, -, hβs⟩⟩ := he
  obtain ⟨-, hαN, -, -⟩ := PV.facts hα
  have hαN' : nrd e.1.1 = p * M := by rw [hαN]; exact_mod_cast hNM
  rw [hzs, show star e.2.1 * (z * e.1.2.1) * e.2.2 = (star e.2.1 * z) * (e.1.2.1 * e.2.2) by
    noncomm_ring, ← mul_smul_comm]
  exact (hdvd_star_mul ht0 hz0 hαN' hpM htp hαt h).mul_right hβs

/-- Exactly one sign glues at `p`, for a quadruple. -/
theorem sgn_iff_not (hp2 : p ≠ 2) {x : Q4} (hx : x ∈ XSet N kp km) (hpN : (p : ℤ) ∣ N)
    (hpN2 : ¬ (p : ℤ) ^ 2 ∣ N) (hpk : ¬ (p : ℤ) ∣ kp) (hsum : (p : ℤ) ∣ kp + km) :
    sgn p x ↔ ¬ HDvd p (x.1 * (x.2.2.1 - x.2.2.2)) := by
  obtain ⟨α, β, yp, ym⟩ := x
  obtain ⟨hα, hβ, ⟨hyp0, hypn, hyp⟩, ⟨hym0, hymn, hym⟩⟩ := hx
  obtain ⟨a, ha, rfl⟩ := PV.exists_eq hα
  obtain ⟨-, -, hβs, -⟩ := PV.facts hβ
  exact glue_sign hp2 (ha ▸ hpN) (not_dvd_all_of_not_sq_dvd ha hpN2) hβs hyp0 hym0 hyp
    (neg_mul_eq_iff.mp hym) (by rw [hypn, Int.cast_natCast]) (by rw [hymn, Int.cast_natCast])
    hpk hsum

/-- **The flip at `p`**: `ι` exchanges `α(y₊ + y₋) ∈ p𝒪` and its negation. -/
theorem sgn_iota_iff_p (hp2 : p ≠ 2) (hNM : (N : ℤ) = p * M) (hpM : ¬ (p : ℤ) ∣ M)
    (hpk : ¬ (p : ℤ) ∣ kp) (hsum : (p : ℤ) ∣ kp + km) {e : Q4 × B2 × B2}
    (he : e ∈ EBase p N kp km) : sgn p (iota p e).1 ↔ ¬ sgn p e.1 := by
  have hpN : (p : ℤ) ∣ N := ⟨M, hNM⟩
  have hpN2 : ¬ (p : ℤ) ^ 2 ∣ N := by
    rintro ⟨k, hk⟩
    apply hpM
    refine ⟨k, mul_left_cancel₀ (by exact_mod_cast hp.out.ne_zero : (p : ℤ) ≠ 0) ?_⟩
    rw [← hNM, hk]; ring
  have hme := iota_mem hNM hpM he
  have gs := sgn_iff_not hp2 hme.1 hpN hpN2 hpk hsum
  have gs0 := sgn_iff_not hp2 he.1 hpN hpN2 hpk hsum
  have ht := (nrd_of_EBase he).1
  obtain ⟨⟨α, β, yp, ym⟩, t, s⟩ := e
  obtain ⟨⟨-, -, ⟨hyp0, -, hyp⟩, ⟨hym0, -, hym⟩⟩, -, -⟩ := id he
  have hαym : α * ym = -(ym * β) := neg_mul_eq_iff.mp hym
  constructor
  · intro h1 h0
    have hF := hdvd_iota_of hNM hpM he (z := yp + ym) (zs := yp - ym)
      (hurwitz.add_mem hyp0 hym0) (by
        show α * (yp - ym) = (yp + ym) * β
        rw [mul_sub, hyp, hαym, sub_neg_eq_add, add_mul]) h0
    rw [← iota_sgn_sub_eq ht] at hF
    exact gs.mp h1 hF
  · intro h0
    have h1 : HDvd p (α * (yp - ym)) := by
      by_contra h2
      exact h0 (gs0.mpr h2)
    have hF := hdvd_iota_of hNM hpM he (z := yp - ym) (zs := yp + ym)
      (hurwitz.sub_mem hyp0 hym0) (by
        show α * (yp + ym) = (yp - ym) * β
        rw [mul_add, hyp, hαym, sub_mul, sub_eq_add_neg]) h1
    rw [← iota_sgn_eq ht] at hF
    exact hF

end Iota

/-! ## Counting the decorations -/

section Count

variable {p : ℕ} [hp : Fact p.Prime] {N kp km : ℕ} {M : ℤ}

open Classical in
/-- A generator `g` with `V_p(α) = ḡ·𝒪ˣ`. -/
noncomputable def gen (p : ℕ) (α : B2) : B2 :=
  if h : ∃ g, g ∈ hurwitz ∧ nrd g = p ∧ ∀ t, t ∈ Vp p α ↔ ∃ u ∈ U1, t = star g * u then
    h.choose else 0

theorem gen_spec (hNM : (N : ℤ) = p * M) (hpM : ¬ (p : ℤ) ∣ M) {α : B2} (hα : α ∈ PV N) :
    gen p α ∈ hurwitz ∧ nrd (gen p α) = p ∧
      ∀ t, t ∈ Vp p α ↔ ∃ u ∈ U1, t = star (gen p α) * u := by
  have hex : ∃ g, g ∈ hurwitz ∧ nrd g = p ∧ ∀ t, t ∈ Vp p α ↔ ∃ u ∈ U1, t = star g * u := by
    obtain ⟨hα0, hαN, -, hαα⟩ := PV.facts hα
    have hαN' : nrd α = p * M := by rw [hαN]; exact_mod_cast hNM
    obtain ⟨g, hg0, hgp, hg⟩ := exists_gen_Vp hα0 (M := M) (by rw [hαα, hNM]) hαN' hpM
      (fun h ↦ hpM (by
        have h2 := sq_dvd_of_hdvd hp.out.ne_zero (N := p * M) (by rw [hαN']; push_cast; ring) h
        rw [pow_two, mul_dvd_mul_iff_left (by exact_mod_cast hp.out.ne_zero)] at h2
        exact h2))
    exact ⟨g, hg0, hgp, hg⟩
  unfold gen
  split_ifs
  exact hex.choose_spec

theorem cancel_star_mul {g u u' : B2} (hg : nrd g = p) (h : star g * u = star g * u') :
    u = u' := by
  have h1 := congrArg (g * ·) h
  simp only [← mul_assoc, mul_star_eq_smul, hg, smul_mul_assoc, one_mul] at h1
  exact smul_right_injective B2 p_ne_zero_q h1

/-- `|{decorated quadruples with P}| = |{quadruples with P}|·|𝒪ˣ|²`. -/
theorem ncard_EBase (hNM : (N : ℤ) = p * M) (hpM : ¬ (p : ℤ) ∣ M) (P : Q4 → Prop) :
    {e ∈ EBase p N kp km | P e.1}.ncard =
      {x ∈ XSet N kp km | P x}.ncard * (U1.ncard * U1.ncard) := by
  rw [← Set.ncard_prod, ← Set.ncard_prod]
  symm
  refine Set.ncard_congr
    (fun z _ ↦ (z.1, star (gen p z.1.1) * z.2.1, star (gen p z.1.2.1) * z.2.2)) ?_ ?_ ?_
  · rintro ⟨x, u, v⟩ ⟨⟨hx, hPx⟩, hu, hv⟩
    have gα := gen_spec hNM hpM hx.1
    have gβ := gen_spec hNM hpM hx.2.1
    exact ⟨⟨hx, (gα.2.2 _).mpr ⟨u, hu, rfl⟩, (gβ.2.2 _).mpr ⟨v, hv, rfl⟩⟩, hPx⟩
  · rintro ⟨x, u, v⟩ ⟨x', u', v'⟩ ⟨⟨hx, -⟩, -, -⟩ - h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h1, h2⟩ := h
    have gα := gen_spec hNM hpM hx.1
    have gβ := gen_spec hNM hpM hx.2.1
    rw [cancel_star_mul gα.2.1 h1, cancel_star_mul gβ.2.1 h2]
  · rintro ⟨x, t, s⟩ ⟨⟨hx, ht, hs⟩, hPx⟩
    change t ∈ Vp p x.1 at ht
    change s ∈ Vp p x.2.1 at hs
    change x ∈ XSet N kp km at hx
    change P x at hPx
    obtain ⟨u, hu, rfl⟩ := ((gen_spec hNM hpM hx.1).2.2 t).mp ht
    obtain ⟨v, hv, rfl⟩ := ((gen_spec hNM hpM hx.2.1).2.2 s).mp hs
    exact ⟨(x, u, v), ⟨⟨hx, hPx⟩, hu, hv⟩, rfl⟩

/-- **Equal halves**: if `ι` carries `P₂` to `P₁`, the quadruples with `P₁` and with `P₂` are
equinumerous. -/
theorem ncard_flip (hNM : (N : ℤ) = p * M) (hpM : ¬ (p : ℤ) ∣ M) (P₁ P₂ : Q4 → Prop)
    (hP : ∀ e ∈ EBase p N kp km, P₁ (iota p e).1 ↔ P₂ e.1) :
    {x ∈ XSet N kp km | P₁ x}.ncard = {x ∈ XSet N kp km | P₂ x}.ncard := by
  have h : {e ∈ EBase p N kp km | P₂ e.1}.ncard = {e ∈ EBase p N kp km | P₁ e.1}.ncard := by
    refine Set.ncard_congr (fun e _ ↦ iota p e) ?_ ?_ ?_
    · rintro e ⟨he, hP2⟩
      exact ⟨iota_mem hNM hpM he, (hP e he).mpr hP2⟩
    · rintro e e' ⟨he, -⟩ ⟨he', -⟩ h
      have h' := congrArg (iota p) h
      rwa [iota_iota (nrd_of_EBase he).1 (nrd_of_EBase he).2,
        iota_iota (nrd_of_EBase he').1 (nrd_of_EBase he').2] at h'
    · rintro e' ⟨he', hP1⟩
      have hme := iota_mem hNM hpM he'
      refine ⟨iota p e', ⟨hme, ?_⟩, iota_iota (nrd_of_EBase he').1 (nrd_of_EBase he').2⟩
      have h2 := hP (iota p e') hme
      rw [iota_iota (nrd_of_EBase he').1 (nrd_of_EBase he').2] at h2
      exact h2.mp hP1
  rw [ncard_EBase hNM hpM, ncard_EBase hNM hpM] at h
  exact (Nat.eq_of_mul_eq_mul_right (Nat.mul_pos U1_ncard_pos U1_ncard_pos) h).symm

/-- **The flip for the count**: for `p ∤ k₊`, `p ∣ k₊ + k₋` and primes `q ∈ A` other than `p`,
the quadruples with `α(y₊+y₋) ∈ q𝒪` (`q ∈ A`) split evenly according to `α(y₊+y₋) ∈ p𝒪`. -/
theorem ncard_sgn_flip (hp2 : p ≠ 2) (hNM : (N : ℤ) = p * M) (hpM : ¬ (p : ℤ) ∣ M)
    (hpk : ¬ (p : ℤ) ∣ kp) (hsum : (p : ℤ) ∣ kp + km) (A : Finset ℕ)
    (hA : ∀ q ∈ A, Nat.Coprime p q) :
    {x ∈ XSet N kp km | sgn p x ∧ ∀ q ∈ A, sgn q x}.ncard =
      {x ∈ XSet N kp km | ¬ sgn p x ∧ ∀ q ∈ A, sgn q x}.ncard := by
  refine ncard_flip hNM hpM _ _ (fun e he ↦ ?_)
  rw [sgn_iota_iff_p hp2 hNM hpM hpk hsum he]
  refine and_congr Iff.rfl (forall₂_congr fun q hq ↦ ?_)
  exact sgn_iota_iff_of_coprime hNM hpM (hA q hq) he

end Count

end TauTrack.GrossZagier.TunnellClasses
