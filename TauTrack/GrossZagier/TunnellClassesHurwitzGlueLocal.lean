
import TauTrack.GrossZagier.TunnellClassesHurwitzInterior

set_option maxHeartbeats 1600000


/-!
Divisibility `z ∈ M𝒪` in the Hurwitz order `𝒪` (`HDvd M z`), read off the coordinates of
`ofCoord hurB`, and the local facts behind the gluing count `GlueCount`
(`docs/TUNNELL-CLASSES-1-2.md` §11.3 step 4, §11.4 item 3):

* `hdvd_two_of_nrd`: `4 ∣ nrd y ⇒ y ∈ 2𝒪` (the prime `2` is ramified in `𝒪`, `P² = 2𝒪`);
* `hdvd_odd_iff`: for odd `M`, an element with integral coordinates lies in `M𝒪` iff `M` divides
  every coordinate;
* `cross_eq_zero_of_isotropic`, `cross_sign_of_isotropic`: two facts about isotropic vectors in
  `𝔽_p³`: an isotropic vector orthogonal to an isotropic `a` is parallel to `a`, and for `u ⊥ a`
  with `u·u = −k²` exactly one of `k a ± a × u` vanishes.
-/

open Quaternion

namespace TauTrack.GrossZagier.TunnellClasses

open TauTrack.GrossZagier TauTrack.GrossZagier.TunnellQuaternions
open TauTrack.S73.HurwitzEmbeddings TauTrack.S73.HurwitzClassOne

/-! ## Divisibility in the Hurwitz order -/

section HDvd

/-- `z ∈ M𝒪`: `z / M` lies in the Hurwitz order. -/
def HDvd (M : ℕ) (z : B2) : Prop := ((M : ℚ)⁻¹ • z) ∈ hurwitz

theorem ofCoord_smul_int (r : ℤ) (w : Fin 4 → ℤ) :
    ofCoord hurB (r • w) = (r : ℚ) • ofCoord hurB w := by
  rw [ofCoord_hurB, ofCoord_hurB]
  ext <;> simp <;> ring

theorem ofCoord_injective : Function.Injective (ofCoord hurB) := by
  intro w v h
  rw [ofCoord_hurB, ofCoord_hurB] at h
  have h0 := congrArg QuaternionAlgebra.re h
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  have h3 := congrArg QuaternionAlgebra.imK h
  simp only at h0 h1 h2 h3
  have e3 : (w 3 : ℚ) = v 3 := by linarith
  have e0 : (w 0 : ℚ) = v 0 := by linarith
  have e1 : (w 1 : ℚ) = v 1 := by linarith
  have e2 : (w 2 : ℚ) = v 2 := by linarith
  funext i
  fin_cases i
  · exact_mod_cast e0
  · exact_mod_cast e1
  · exact_mod_cast e2
  · exact_mod_cast e3

theorem hdvd_ofCoord_iff {M : ℕ} (hM : M ≠ 0) (w : Fin 4 → ℤ) :
    HDvd M (ofCoord hurB w) ↔ ∀ i, (M : ℤ) ∣ w i := by
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM
  constructor
  · intro h
    obtain ⟨v, hv⟩ := mem_hurwitz.mp h
    have e : ofCoord hurB w = ofCoord hurB ((M : ℤ) • v) := by
      rw [ofCoord_smul_int, hv, smul_smul]
      push_cast
      rw [mul_inv_cancel₀ hM', one_smul]
    have e' := ofCoord_injective e
    intro i
    exact ⟨v i, by rw [e']; simp⟩
  · intro h
    choose v hv using h
    refine mem_hurwitz.mpr ⟨v, ?_⟩
    have e : w = (M : ℤ) • v := funext fun i ↦ by simp [hv i]
    rw [e, ofCoord_smul_int, smul_smul]
    push_cast
    rw [inv_mul_cancel₀ hM', one_smul]

theorem mem_of_hdvd {M : ℕ} (hM : M ≠ 0) {z : B2} (h : HDvd M z) : z ∈ hurwitz := by
  have e : z = ((M : ℤ) : ℚ) • ((M : ℚ)⁻¹ • z) := by
    rw [smul_smul]
    push_cast
    rw [mul_inv_cancel₀ (by exact_mod_cast hM), one_smul]
  rw [e]
  obtain ⟨v, hv⟩ := mem_hurwitz.mp h
  rw [← hv, ← ofCoord_smul_int]
  exact mem_hurwitz.mpr ⟨_, rfl⟩

theorem hdvd_one {z : B2} (hz : z ∈ hurwitz) : HDvd 1 z := by
  simpa [HDvd] using hz

theorem hdvd_smul_self (M : ℕ) {x : B2} (hx : x ∈ hurwitz) : HDvd M ((M : ℚ) • x) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [HDvd, hurwitz.zero_mem]
  · unfold HDvd
    rw [smul_smul, inv_mul_cancel₀ (by exact_mod_cast hM.ne'), one_smul]
    exact hx

theorem HDvd.add {M : ℕ} {z z' : B2} (h : HDvd M z) (h' : HDvd M z') : HDvd M (z + z') := by
  unfold HDvd at *
  rw [smul_add]
  exact hurwitz.add_mem h h'

theorem HDvd.neg {M : ℕ} {z : B2} (h : HDvd M z) : HDvd M (-z) := by
  unfold HDvd at *
  rw [smul_neg]
  exact hurwitz.neg_mem h

theorem HDvd.mul_left {M : ℕ} {z : B2} (h : HDvd M z) {x : B2} (hx : x ∈ hurwitz) :
    HDvd M (x * z) := by
  unfold HDvd at *
  rw [← mul_smul_comm]
  exact hurwitz.mul_mem hx h

theorem HDvd.mul_right {M : ℕ} {z : B2} (h : HDvd M z) {x : B2} (hx : x ∈ hurwitz) :
    HDvd M (z * x) := by
  unfold HDvd at *
  rw [← smul_mul_assoc]
  exact hurwitz.mul_mem h hx

/-- **CRT**: `z ∈ q₁𝒪` and `z ∈ q₂𝒪` with `q₁, q₂` coprime give `z ∈ q₁q₂𝒪`. -/
theorem HDvd.mul_of_coprime {q₁ q₂ : ℕ} (hcop : Nat.Coprime q₁ q₂) {z : B2} (h₁ : HDvd q₁ z)
    (h₂ : HDvd q₂ z) : HDvd (q₁ * q₂) z := by
  rcases Nat.eq_zero_or_pos q₁ with rfl | hq₁
  · simpa using h₁
  rcases Nat.eq_zero_or_pos q₂ with rfl | hq₂
  · simpa using h₂
  obtain ⟨w, rfl⟩ := mem_hurwitz.mp (mem_of_hdvd hq₁.ne' h₁)
  rw [hdvd_ofCoord_iff hq₁.ne'] at h₁
  rw [hdvd_ofCoord_iff hq₂.ne'] at h₂
  rw [hdvd_ofCoord_iff (by positivity)]
  intro i
  push_cast
  exact (Nat.Coprime.isCoprime hcop).mul_dvd (h₁ i) (h₂ i)

/-- **Cancelling a factor prime to `q`**: `rz ∈ q𝒪`, `z ∈ 𝒪`, `(r, q) = 1` give `z ∈ q𝒪`. -/
theorem HDvd.of_zsmul {q : ℕ} {r : ℤ} (hcop : IsCoprime r q) {z : B2} (hz : z ∈ hurwitz)
    (h : HDvd q ((r : ℚ) • z)) : HDvd q z := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [HDvd]
  obtain ⟨w, rfl⟩ := mem_hurwitz.mp hz
  rw [← ofCoord_smul_int, hdvd_ofCoord_iff hq.ne'] at h
  rw [hdvd_ofCoord_iff hq.ne']
  intro i
  have h' := h i
  simp only [Pi.smul_apply, smul_eq_mul] at h'
  exact hcop.symm.dvd_of_dvd_mul_left h'

/-- `z ∈ (q₁q₂)𝒪` from `z ∈ q₁𝒪` and `z/q₁ ∈ q₂𝒪`. -/
theorem HDvd.mul_of_div {q₁ q₂ : ℕ} {z : B2} (h : HDvd q₂ ((q₁ : ℚ)⁻¹ • z)) :
    HDvd (q₁ * q₂) z := by
  unfold HDvd at *
  rw [smul_smul] at h
  push_cast
  rw [mul_inv, mul_comm]
  exact h

end HDvd

/-! ## Coordinates -/

section Coord

theorem nrd_int_of_mem {x : B2} (hx : x ∈ hurwitz) : ∃ k : ℤ, nrd x = k := by
  obtain ⟨n, hn⟩ := exists_nrd_eq_nat hx
  exact ⟨n, by rw [hn]; norm_cast⟩

/-- An element with integral coordinates. -/
theorem int_coord_mem (x0 x1 x2 x3 : ℤ) :
    (⟨x0, x1, x2, x3⟩ : B2) = ofCoord hurB ![x0 - x3, x1 - x3, x2 - x3, 2 * x3] := by
  rw [ofCoord_hurB]
  ext <;> simp

/-- **For odd `M`, an element with integral coordinates lies in `M𝒪` iff `M` divides every
coordinate.** -/
theorem hdvd_odd_iff {M : ℕ} (hM : Odd M) (x0 x1 x2 x3 : ℤ) :
    HDvd M ⟨x0, x1, x2, x3⟩ ↔
      (M : ℤ) ∣ x0 ∧ (M : ℤ) ∣ x1 ∧ (M : ℤ) ∣ x2 ∧ (M : ℤ) ∣ x3 := by
  have hM0 : M ≠ 0 := by rintro rfl; simp at hM
  have hcop : IsCoprime (M : ℤ) 2 := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have : Nat.Coprime M 2 := (Nat.coprime_two_right).mpr hM
    exact_mod_cast this
  rw [int_coord_mem, hdvd_ofCoord_iff hM0]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three] at h0 h1 h2 h3
    have h3' : (M : ℤ) ∣ x3 := hcop.dvd_of_dvd_mul_left h3
    refine ⟨?_, ?_, ?_, h3'⟩
    · have := dvd_add h0 h3'; simpa using this
    · have := dvd_add h1 h3'; simpa using this
    · have := dvd_add h2 h3'; simpa using this
  · rintro ⟨h0, h1, h2, h3⟩ i
    fin_cases i
    · exact dvd_sub h0 h3
    · exact dvd_sub h1 h3
    · exact dvd_sub h2 h3
    · exact dvd_mul_of_dvd_right h3 2

theorem hurQ_mod_four (a b c d : ZMod 4)
    (h : a ^ 2 + a * d + b ^ 2 + b * d + c ^ 2 + c * d + d ^ 2 = 0) :
    2 * a = 0 ∧ 2 * b = 0 ∧ 2 * c = 0 ∧ 2 * d = 0 := by
  revert a b c d
  decide

theorem two_dvd_of_zmod_four {x : ℤ} (h : 2 * (x : ZMod 4) = 0) : (2 : ℤ) ∣ x := by
  have h' : ((2 * x : ℤ) : ZMod 4) = 0 := by push_cast; exact h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h'
  obtain ⟨k, hk⟩ := h'
  exact ⟨k, by push_cast at hk; omega⟩

/-- **`4 ∣ nrd y ⇒ y ∈ 2𝒪`.** -/
theorem hdvd_two_of_nrd {y : B2} (hy : y ∈ hurwitz) {k : ℤ} (hk : nrd y = 4 * k) : HDvd 2 y := by
  obtain ⟨w, rfl⟩ := mem_hurwitz.mp hy
  rw [TauTrack.S73.HurwitzOrbits.nrd_ofCoord] at hk
  have hk' : w 0 ^ 2 + w 0 * w 3 + w 1 ^ 2 + w 1 * w 3 + w 2 ^ 2 + w 2 * w 3 + w 3 ^ 2 = 4 * k := by
    exact_mod_cast hk
  have hz := congrArg (fun x : ℤ ↦ (x : ZMod 4)) hk'
  simp only [Int.cast_add, Int.cast_mul, Int.cast_pow] at hz
  have h4 : ((4 : ℤ) : ZMod 4) = 0 := by decide
  rw [h4, zero_mul] at hz
  obtain ⟨h0, h1, h2, h3⟩ := hurQ_mod_four _ _ _ _ hz
  rw [hdvd_ofCoord_iff (by norm_num)]
  intro i
  fin_cases i
  · exact two_dvd_of_zmod_four h0
  · exact two_dvd_of_zmod_four h1
  · exact two_dvd_of_zmod_four h2
  · exact two_dvd_of_zmod_four h3

/-- **`4^e ∣ nrd y ⇒ y ∈ 2^e𝒪`.** -/
theorem hdvd_two_pow_of_nrd (e : ℕ) {y : B2} (hy : y ∈ hurwitz) {k : ℤ}
    (hk : nrd y = 4 ^ e * k) : HDvd (2 ^ e) y := by
  induction e generalizing y k with
  | zero => simpa [HDvd] using hy
  | succ e ih =>
    have h2 : HDvd 2 y := hdvd_two_of_nrd hy (k := 4 ^ e * k) (by rw [hk]; push_cast; ring)
    have hy' : ((2 : ℕ) : ℚ)⁻¹ • y ∈ hurwitz := h2
    have hn : nrd (((2 : ℕ) : ℚ)⁻¹ • y) = 4 ^ e * k := by
      have : nrd (((2 : ℕ) : ℚ)⁻¹ • y) = (1 / 4) * nrd y := by
        simp only [nrd, QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
          QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, smul_eq_mul]
        push_cast
        ring
      rw [this, hk]
      ring
    have := (ih hy' hn).mul_of_div
    rw [pow_succ', ← mul_comm]
    simpa [mul_comm] using this

/-- A pure element of `𝒪` has integral coordinates. -/
theorem pure_int_of_mem {x : B2} (hx : x ∈ hurwitz) (h0 : x.re = 0) :
    ∃ v : ℤ × ℤ × ℤ, x = pureQ v.1 v.2.1 v.2.2 := by
  obtain ⟨w, rfl⟩ := mem_hurwitz.mp hx
  rw [ofCoord_hurB] at h0 ⊢
  simp only at h0
  have hw3 : (w 3 : ℚ) = -2 * w 0 := by linarith
  have hw3' : w 3 = -2 * w 0 := by exact_mod_cast hw3
  refine ⟨(w 1 - w 0, w 2 - w 0, -w 0), ?_⟩
  ext <;> simp [pureQ, hw3'] <;> ring_nf

end Coord

/-! ## Isotropic vectors over a field -/

section Isotropic

variable {F : Type*} [Field F]

/-- One coordinate of the cross product of two orthogonal isotropic vectors. -/
theorem cross3_eq_zero_of_isotropic {x1 x2 x3 y1 y2 y3 : F}
    (hxx : x1 ^ 2 + x2 ^ 2 + x3 ^ 2 = 0) (hyy : y1 ^ 2 + y2 ^ 2 + y3 ^ 2 = 0)
    (hxy : x1 * y1 + x2 * y2 + x3 * y3 = 0) : x1 * y2 - x2 * y1 = 0 := by
  linear_combination (exp := 2) (y1 ^ 2 + y2 ^ 2) * hxx -
    (x1 * y1 + x2 * y2 - x3 * y3) * hxy - x3 ^ 2 * hyy

/-- **An isotropic vector orthogonal to an isotropic vector is parallel to it** (`x × y = 0`). -/
theorem cross_eq_zero_of_isotropic {x1 x2 x3 y1 y2 y3 : F}
    (hxx : x1 ^ 2 + x2 ^ 2 + x3 ^ 2 = 0) (hyy : y1 ^ 2 + y2 ^ 2 + y3 ^ 2 = 0)
    (hxy : x1 * y1 + x2 * y2 + x3 * y3 = 0) :
    x2 * y3 - x3 * y2 = 0 ∧ x3 * y1 - x1 * y3 = 0 ∧ x1 * y2 - x2 * y1 = 0 :=
  ⟨cross3_eq_zero_of_isotropic (x1 := x2) (x2 := x3) (x3 := x1) (y1 := y2) (y2 := y3) (y3 := y1)
      (by linear_combination hxx) (by linear_combination hyy) (by linear_combination hxy),
    cross3_eq_zero_of_isotropic (x1 := x3) (x2 := x1) (x3 := x2) (y1 := y3) (y2 := y1) (y3 := y2)
      (by linear_combination hxx) (by linear_combination hyy) (by linear_combination hxy),
    cross3_eq_zero_of_isotropic hxx hyy hxy⟩

/-- The core of `cross_sign_of_isotropic`, when `a₁ ≠ 0`. -/
theorem cross_sign_aux {a1 a2 a3 u1 u2 u3 k : F} (ha1 : a1 ≠ 0)
    (haa : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = 0) (hau : a1 * u1 + a2 * u2 + a3 * u3 = 0)
    (huu : u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + k ^ 2 = 0) :
    (k * a1 + (a2 * u3 - a3 * u2) = 0 ∧ k * a2 + (a3 * u1 - a1 * u3) = 0 ∧
        k * a3 + (a1 * u2 - a2 * u1) = 0) ∨
      (k * a1 - (a2 * u3 - a3 * u2) = 0 ∧ k * a2 - (a3 * u1 - a1 * u3) = 0 ∧
        k * a3 - (a1 * u2 - a2 * u1) = 0) := by
  set w1 := a2 * u3 - a3 * u2 with hw1
  set w2 := a3 * u1 - a1 * u3 with hw2
  set w3 := a1 * u2 - a2 * u1 with hw3
  have hsq : (w1 - k * a1) * (w1 + k * a1) = 0 := by
    rw [hw1]
    linear_combination (u2 ^ 2 + u3 ^ 2) * haa -
      (a1 * u1 + a2 * u2 + a3 * u3 - 2 * a1 * u1) * hau - a1 ^ 2 * huu
  have h12 : w1 * a2 - w2 * a1 = 0 := by
    rw [hw1, hw2]
    linear_combination u3 * haa - a3 * hau
  have h13 : w3 * a1 - w1 * a3 = 0 := by
    rw [hw1, hw3]
    linear_combination u2 * haa - a2 * hau
  rcases mul_eq_zero.mp hsq with h | h
  · right
    have e1 : w1 = k * a1 := by linear_combination h
    refine ⟨by linear_combination -h, ?_, ?_⟩
    · have : (k * a2 - w2) * a1 = 0 := by linear_combination -(a2 * h) + h12
      rcases mul_eq_zero.mp this with h' | h'
      · exact h'
      · exact absurd h' ha1
    · have : (k * a3 - w3) * a1 = 0 := by linear_combination -(a3 * h) - h13
      rcases mul_eq_zero.mp this with h' | h'
      · exact h'
      · exact absurd h' ha1
  · left
    refine ⟨by linear_combination h, ?_, ?_⟩
    · have : (k * a2 + w2) * a1 = 0 := by linear_combination a2 * h - h12
      rcases mul_eq_zero.mp this with h' | h'
      · exact h'
      · exact absurd h' ha1
    · have : (k * a3 + w3) * a1 = 0 := by linear_combination a3 * h + h13
      rcases mul_eq_zero.mp this with h' | h'
      · exact h'
      · exact absurd h' ha1

/-- **Exactly one sign**: for `a ≠ 0` isotropic, `u ⊥ a` with `u·u = −k²`, one of `k a ± a × u`
vanishes. -/
theorem cross_sign_of_isotropic {a1 a2 a3 u1 u2 u3 k : F} (ha : a1 ≠ 0 ∨ a2 ≠ 0 ∨ a3 ≠ 0)
    (haa : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = 0) (hau : a1 * u1 + a2 * u2 + a3 * u3 = 0)
    (huu : u1 ^ 2 + u2 ^ 2 + u3 ^ 2 + k ^ 2 = 0) :
    (k * a1 + (a2 * u3 - a3 * u2) = 0 ∧ k * a2 + (a3 * u1 - a1 * u3) = 0 ∧
        k * a3 + (a1 * u2 - a2 * u1) = 0) ∨
      (k * a1 - (a2 * u3 - a3 * u2) = 0 ∧ k * a2 - (a3 * u1 - a1 * u3) = 0 ∧
        k * a3 - (a1 * u2 - a2 * u1) = 0) := by
  rcases ha with ha | ha | ha
  · exact cross_sign_aux ha haa hau huu
  · rcases cross_sign_aux (a1 := a2) (a2 := a3) (a3 := a1) (u1 := u2) (u2 := u3) (u3 := u1) (k := k) ha
      (by linear_combination haa) (by linear_combination hau) (by linear_combination huu) with
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h3, h1, h2⟩
    · exact Or.inr ⟨h3, h1, h2⟩
  · rcases cross_sign_aux (a1 := a3) (a2 := a1) (a3 := a2) (u1 := u3) (u2 := u1) (u3 := u2) (k := k) ha
      (by linear_combination haa) (by linear_combination hau) (by linear_combination huu) with
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h2, h3, h1⟩
    · exact Or.inr ⟨h2, h3, h1⟩

/-- Two isotropic vectors with `a_i c_i = 0` for each `i`: one of them vanishes. -/
theorem isotropic_disjoint_support {a1 a2 a3 c1 c2 c3 : F}
    (haa : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = 0) (hcc : c1 ^ 2 + c2 ^ 2 + c3 ^ 2 = 0)
    (h1 : a1 * c1 = 0) (h2 : a2 * c2 = 0) (h3 : a3 * c3 = 0) :
    (a1 = 0 ∧ a2 = 0 ∧ a3 = 0) ∨ (c1 = 0 ∧ c2 = 0 ∧ c3 = 0) := by
  rcases mul_eq_zero.mp h1 with h1 | h1 <;> rcases mul_eq_zero.mp h2 with h2 | h2 <;>
    rcases mul_eq_zero.mp h3 with h3 | h3 <;> subst_vars
  all_goals first
    | exact Or.inl ⟨rfl, rfl, rfl⟩
    | exact Or.inr ⟨rfl, rfl, rfl⟩
    | (left; simp_all; done)
    | (right; simp_all; done)

end Isotropic

/-! ## Pure quaternions and intertwiners -/

section Quat

theorem star_pureQ (a1 a2 a3 : ℤ) : star (pureQ a1 a2 a3) = -pureQ a1 a2 a3 := by
  ext <;> simp [pureQ]

theorem pureQ_mul_pureQ (a1 a2 a3 u1 u2 u3 : ℤ) :
    pureQ a1 a2 a3 * pureQ u1 u2 u3 =
      ⟨((-(a1 * u1 + a2 * u2 + a3 * u3) : ℤ) : ℚ), ((a2 * u3 - a3 * u2 : ℤ) : ℚ),
        ((a3 * u1 - a1 * u3 : ℤ) : ℚ), ((a1 * u2 - a2 * u1 : ℤ) : ℚ)⟩ := by
  ext <;> simp [pureQ] <;> ring

theorem nrd_pureQ' (a1 a2 a3 : ℤ) : nrd (pureQ a1 a2 a3) = ((a1 ^ 2 + a2 ^ 2 + a3 ^ 2 : ℤ) : ℚ) := by
  simp [nrd, pureQ]

theorem pureQ_mem (a1 a2 a3 : ℤ) : pureQ a1 a2 a3 ∈ hurwitz := by
  have := mem_hurwitz_of_int 0 a1 a2 a3
  simpa [pureQ] using this

/-- An element anticommuting with a nonzero pure `α` is pure and orthogonal to `α`. -/
theorem anticomm_pure {a1 a2 a3 : ℤ} (ha : a1 ≠ 0 ∨ a2 ≠ 0 ∨ a3 ≠ 0) {u : B2}
    (h : pureQ a1 a2 a3 * u = -(u * pureQ a1 a2 a3)) :
    u.re = 0 ∧ (a1 : ℚ) * u.imI + a2 * u.imJ + a3 * u.imK = 0 := by
  have h0 := congrArg QuaternionAlgebra.re h
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  have h3 := congrArg QuaternionAlgebra.imK h
  simp [pureQ] at h0 h1 h2 h3
  refine ⟨?_, by linarith⟩
  rcases ha with ha | ha | ha
  · have ha' : (a1 : ℚ) ≠ 0 := by exact_mod_cast ha
    have : (a1 : ℚ) * u.re = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left ha'
  · have ha' : (a2 : ℚ) ≠ 0 := by exact_mod_cast ha
    have : (a2 : ℚ) * u.re = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left ha'
  · have ha' : (a3 : ℚ) ≠ 0 := by exact_mod_cast ha
    have : (a3 : ℚ) * u.re = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left ha'

/-- `y ∈ Hom⁺`, `e ∈ Hom⁻` (or the reverse): `y ē` anticommutes with `α`. -/
theorem anticomm_of_hom {α β y e : B2} (hα : star α = -α) (hβ : star β = -β) {ε : ℚ}
    (hε : ε * ε = 1) (hy : α * y = ε • (y * β)) (he : α * e = -(ε • (e * β))) :
    α * (y * star e) = -((y * star e) * α) := by
  have he' : β * star e = -(ε • (star e * α)) := by
    have := congrArg star he
    rw [star_mul, star_neg, Quaternion.star_smul, star_mul, hα, hβ] at this
    simp only [mul_neg, neg_mul] at this
    have h2 := congrArg (fun x ↦ ε • x) this
    simp only [smul_neg, smul_smul, hε, one_smul] at h2
    rw [h2]
    simp
  rw [← mul_assoc, hy, smul_mul_assoc, mul_assoc, he', mul_neg, mul_smul_comm, smul_neg, smul_smul,
    hε, one_smul, mul_assoc]

end Quat

/-! ## Gluing at an odd prime -/

section OddPrime

variable {p : ℕ} [hp : Fact p.Prime]

theorem isCoprime_of_not_dvd {x : ℤ} (h : ¬ (p : ℤ) ∣ x) : IsCoprime x p :=
  ((Nat.prime_iff_prime_int.mp hp.out).irreducible.coprime_iff_not_dvd.mpr h).symm

theorem zmod_eq_zero_iff (x : ℤ) : (x : ZMod p) = 0 ↔ (p : ℤ) ∣ x :=
  ZMod.intCast_zmod_eq_zero_iff_dvd x p

/-- `hdvd_odd_iff` in `ZMod p`. -/
theorem hdvd_prime_iff (hp2 : p ≠ 2) (x0 x1 x2 x3 : ℤ) :
    HDvd p ⟨x0, x1, x2, x3⟩ ↔
      (x0 : ZMod p) = 0 ∧ (x1 : ZMod p) = 0 ∧ (x2 : ZMod p) = 0 ∧ (x3 : ZMod p) = 0 := by
  rw [hdvd_odd_iff (hp.out.odd_of_ne_two hp2), zmod_eq_zero_iff, zmod_eq_zero_iff,
    zmod_eq_zero_iff, zmod_eq_zero_iff]

omit hp in
theorem ne_zero_of_not_dvd {a1 a2 a3 : ℤ} (ha : ¬ ((p : ℤ) ∣ a1 ∧ (p : ℤ) ∣ a2 ∧ (p : ℤ) ∣ a3)) :
    a1 ≠ 0 ∨ a2 ≠ 0 ∨ a3 ≠ 0 := by
  by_contra h
  simp only [not_or, ne_eq, not_not] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  exact ha ⟨dvd_zero _, dvd_zero _, dvd_zero _⟩

theorem zmod_ne_zero_of_not_dvd {a1 a2 a3 : ℤ}
    (ha : ¬ ((p : ℤ) ∣ a1 ∧ (p : ℤ) ∣ a2 ∧ (p : ℤ) ∣ a3)) :
    (a1 : ZMod p) ≠ 0 ∨ (a2 : ZMod p) ≠ 0 ∨ (a3 : ZMod p) ≠ 0 := by
  rw [Ne, Ne, Ne, zmod_eq_zero_iff, zmod_eq_zero_iff, zmod_eq_zero_iff]
  tauto

/-- **The isotropic step of Lemma P**: if `u ∈ 𝒪` anticommutes with `α = φ_a`, `p ∣ |a|²`,
`p ∣ nrd u`, then `αu ∈ p𝒪`. -/
theorem hdvd_mul_of_anticomm (hp2 : p ≠ 2) {a1 a2 a3 : ℤ}
    (haN : (p : ℤ) ∣ a1 ^ 2 + a2 ^ 2 + a3 ^ 2)
    (ha : ¬ ((p : ℤ) ∣ a1 ∧ (p : ℤ) ∣ a2 ∧ (p : ℤ) ∣ a3)) {u : B2} (hu : u ∈ hurwitz)
    (h : pureQ a1 a2 a3 * u = -(u * pureQ a1 a2 a3)) {n : ℤ} (hn : nrd u = n)
    (hpn : (p : ℤ) ∣ n) : HDvd p (pureQ a1 a2 a3 * u) := by
  obtain ⟨hre, hdot⟩ := anticomm_pure (ne_zero_of_not_dvd ha) h
  obtain ⟨U, rfl⟩ := pure_int_of_mem hu hre
  simp only [pureQ] at hdot
  have hdot' : a1 * U.1 + a2 * U.2.1 + a3 * U.2.2 = 0 := by exact_mod_cast hdot
  rw [nrd_pureQ'] at hn
  have hn' : U.1 ^ 2 + U.2.1 ^ 2 + U.2.2 ^ 2 = n := by exact_mod_cast hn
  rw [pureQ_mul_pureQ, hdvd_prime_iff hp2]
  have haa : (a1 : ZMod p) ^ 2 + (a2 : ZMod p) ^ 2 + (a3 : ZMod p) ^ 2 = 0 := by
    have := (zmod_eq_zero_iff _).mpr haN
    push_cast at this
    exact this
  have huu : (U.1 : ZMod p) ^ 2 + (U.2.1 : ZMod p) ^ 2 + (U.2.2 : ZMod p) ^ 2 = 0 := by
    have := (zmod_eq_zero_iff _).mpr hpn
    rw [← hn'] at this
    push_cast at this
    exact this
  have hau : (a1 : ZMod p) * U.1 + (a2 : ZMod p) * U.2.1 + (a3 : ZMod p) * U.2.2 = 0 := by
    have := congrArg (fun x : ℤ ↦ (x : ZMod p)) hdot'
    push_cast at this
    exact this
  obtain ⟨c1, c2, c3⟩ := cross_eq_zero_of_isotropic haa huu hau
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hdot']; simp
  · push_cast; exact c1
  · push_cast; exact c2
  · push_cast; exact c3

/-- `(y + εy')ȳ = nrd y + ε·y'ȳ`. -/
theorem add_smul_mul_star (y y' : B2) (ε : ℚ) :
    (y + ε • y') * star y = ((nrd y : ℚ) : B2) + ε • (y' * star y) := by
  rw [add_mul, mul_star_eq_nrd, smul_mul_assoc]
  rfl

/-- **The sign condition at `p ∤ k₊`**: with `u = y₋ȳ₊ = φ_U`, `α(y₊ + εy₋) ∈ p𝒪` iff
`k₊ a + ε a × U ≡ 0 (mod p)`. -/
theorem hdvd_sign_iff (hp2 : p ≠ 2) {a1 a2 a3 : ℤ} {yp ym : B2} (hyp : yp ∈ hurwitz)
    (hym : ym ∈ hurwitz) {kp : ℤ} (hkp : nrd yp = kp) (hpk : ¬ (p : ℤ) ∣ kp)
    {U : ℤ × ℤ × ℤ} (hU : ym * star yp = pureQ U.1 U.2.1 U.2.2)
    (hdot : a1 * U.1 + a2 * U.2.1 + a3 * U.2.2 = 0) (ε : ℤ) :
    HDvd p (pureQ a1 a2 a3 * (yp + (ε : ℚ) • ym)) ↔
      ((kp * a1 + ε * (a2 * U.2.2 - a3 * U.2.1) : ℤ) : ZMod p) = 0 ∧
      ((kp * a2 + ε * (a3 * U.1 - a1 * U.2.2) : ℤ) : ZMod p) = 0 ∧
      ((kp * a3 + ε * (a1 * U.2.1 - a2 * U.1) : ℤ) : ZMod p) = 0 := by
  have hz : pureQ a1 a2 a3 * (yp + (ε : ℚ) • ym) ∈ hurwitz := by
    refine hurwitz.mul_mem (pureQ_mem _ _ _) (hurwitz.add_mem hyp ?_)
    rw [Int.cast_smul_eq_zsmul ℚ ε ym]
    exact hurwitz.zsmul_mem hym ε
  have key : pureQ a1 a2 a3 * (yp + (ε : ℚ) • ym) * star yp =
      ⟨((-(ε * (a1 * U.1 + a2 * U.2.1 + a3 * U.2.2)) : ℤ) : ℚ),
        ((kp * a1 + ε * (a2 * U.2.2 - a3 * U.2.1) : ℤ) : ℚ),
        ((kp * a2 + ε * (a3 * U.1 - a1 * U.2.2) : ℤ) : ℚ),
        ((kp * a3 + ε * (a1 * U.2.1 - a2 * U.1) : ℤ) : ℚ)⟩ := by
    rw [mul_assoc, add_smul_mul_star, hU, hkp]
    ext <;> simp [pureQ] <;> ring
  have hcop : IsCoprime kp (p : ℤ) := isCoprime_of_not_dvd hpk
  constructor
  · intro h
    have h' := h.mul_right (TauTrack.S73.HurwitzOrbits.star_mem hyp)
    rw [key, hdvd_prime_iff hp2] at h'
    exact h'.2
  · intro h
    have h' : HDvd p (pureQ a1 a2 a3 * (yp + (ε : ℚ) • ym) * star yp) := by
      rw [key, hdvd_prime_iff hp2]
      refine ⟨?_, h⟩
      rw [hdot]; simp
    have h'' := h'.mul_right hyp
    rw [mul_assoc, TauTrack.S73.QuaternionOrders.star_mul_eq_nrd, hkp,
      QuaternionAlgebra.mul_coe_eq_smul] at h''
    exact HDvd.of_zsmul hcop hz h''

theorem zmod_two_ne_zero (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp this)

/-- **Exactly one sign glues** at an odd prime `p ∣ |a|²` with `p ∤ k₊`, `p ∣ k₊ + k₋`:
`α(y₊ + y₋) ∈ p𝒪` iff `α(y₊ − y₋) ∉ p𝒪`. -/
theorem glue_sign (hp2 : p ≠ 2) {a1 a2 a3 : ℤ} (haN : (p : ℤ) ∣ a1 ^ 2 + a2 ^ 2 + a3 ^ 2)
    (ha : ¬ ((p : ℤ) ∣ a1 ∧ (p : ℤ) ∣ a2 ∧ (p : ℤ) ∣ a3)) {β yp ym : B2} (hβ : star β = -β)
    (hyp : yp ∈ hurwitz) (hym : ym ∈ hurwitz) (hp : pureQ a1 a2 a3 * yp = yp * β)
    (hm : pureQ a1 a2 a3 * ym = -(ym * β)) {kp km : ℤ} (hkp : nrd yp = kp) (hkm : nrd ym = km)
    (hpk : ¬ (p : ℤ) ∣ kp) (hsum : (p : ℤ) ∣ kp + km) :
    HDvd p (pureQ a1 a2 a3 * (yp + ym)) ↔ ¬ HDvd p (pureQ a1 a2 a3 * (yp - ym)) := by
  have hanti : pureQ a1 a2 a3 * (ym * star yp) = -((ym * star yp) * pureQ a1 a2 a3) :=
    anticomm_of_hom (star_pureQ a1 a2 a3) hβ (ε := -1) (by norm_num) (by rw [hm]; simp)
      (by rw [hp]; simp)
  have hu : ym * star yp ∈ hurwitz := hurwitz.mul_mem hym (TauTrack.S73.HurwitzOrbits.star_mem hyp)
  obtain ⟨hre, hdot⟩ := anticomm_pure (ne_zero_of_not_dvd ha) hanti
  obtain ⟨U, hU⟩ := pure_int_of_mem hu hre
  rw [hU] at hdot
  simp only [pureQ] at hdot
  have hdot' : a1 * U.1 + a2 * U.2.1 + a3 * U.2.2 = 0 := by exact_mod_cast hdot
  have hnU : U.1 ^ 2 + U.2.1 ^ 2 + U.2.2 ^ 2 = km * kp := by
    have h := congrArg nrd hU
    rw [TauTrack.S73.QuaternionOrders.nrd_mul, TauTrack.S73.HurwitzOrbits.nrd_star, hkm, hkp,
      nrd_pureQ'] at h
    exact_mod_cast h.symm
  have hplus := hdvd_sign_iff hp2 hyp hym hkp hpk hU hdot' 1
  have hminus := hdvd_sign_iff hp2 hyp hym hkp hpk hU hdot' (-1)
  simp only [Int.cast_one, one_smul, Int.cast_neg, neg_smul, ← sub_eq_add_neg] at hplus hminus
  rw [hplus, hminus]
  push_cast
  have haa : (a1 : ZMod p) ^ 2 + (a2 : ZMod p) ^ 2 + (a3 : ZMod p) ^ 2 = 0 := by
    have := (zmod_eq_zero_iff _).mpr haN
    push_cast at this
    exact this
  have hau : (a1 : ZMod p) * U.1 + (a2 : ZMod p) * U.2.1 + (a3 : ZMod p) * U.2.2 = 0 := by
    have := congrArg (fun x : ℤ ↦ (x : ZMod p)) hdot'
    push_cast at this
    exact this
  have hsum' : (kp : ZMod p) + km = 0 := by
    have := (zmod_eq_zero_iff _).mpr hsum
    push_cast at this
    exact this
  have huu : (U.1 : ZMod p) ^ 2 + (U.2.1 : ZMod p) ^ 2 + (U.2.2 : ZMod p) ^ 2 +
      (kp : ZMod p) ^ 2 = 0 := by
    have := congrArg (fun x : ℤ ↦ (x : ZMod p)) hnU
    push_cast at this
    rw [this]
    linear_combination (kp : ZMod p) * hsum'
  have hk : (kp : ZMod p) ≠ 0 := by rwa [Ne, zmod_eq_zero_iff]
  have h2 := zmod_two_ne_zero hp2
  have ha' := zmod_ne_zero_of_not_dvd ha
  rcases cross_sign_of_isotropic ha' haa hau huu with ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩
  · constructor
    · intro _ hm'
      obtain ⟨m1, m2, m3⟩ := hm'
      have e1 : (2 * (kp : ZMod p)) * a1 = 0 := by linear_combination h1 + m1
      have e2 : (2 * (kp : ZMod p)) * a2 = 0 := by linear_combination h2' + m2
      have e3 : (2 * (kp : ZMod p)) * a3 = 0 := by linear_combination h3 + m3
      have hne : (2 * (kp : ZMod p)) ≠ 0 := mul_ne_zero h2 hk
      rcases ha' with h | h | h
      · exact h ((mul_eq_zero.mp e1).resolve_left hne)
      · exact h ((mul_eq_zero.mp e2).resolve_left hne)
      · exact h ((mul_eq_zero.mp e3).resolve_left hne)
    · intro _
      exact ⟨by linear_combination h1, by linear_combination h2', by linear_combination h3⟩
  · constructor
    · intro hp' _
      obtain ⟨m1, m2, m3⟩ := hp'
      have e1 : (2 * (kp : ZMod p)) * a1 = 0 := by linear_combination h1 + m1
      have e2 : (2 * (kp : ZMod p)) * a2 = 0 := by linear_combination h2' + m2
      have e3 : (2 * (kp : ZMod p)) * a3 = 0 := by linear_combination h3 + m3
      have hne : (2 * (kp : ZMod p)) ≠ 0 := mul_ne_zero h2 hk
      rcases ha' with h | h | h
      · exact h ((mul_eq_zero.mp e1).resolve_left hne)
      · exact h ((mul_eq_zero.mp e2).resolve_left hne)
      · exact h ((mul_eq_zero.mp e3).resolve_left hne)
    · intro hn
      exact absurd ⟨by linear_combination h1, by linear_combination h2', by linear_combination h3⟩
        hn

/-- **Lemma P**, given an auxiliary intertwiner of the other sign with norm prime to `p`:
`y ∈ 𝒪`, `αy = ε yβ`, `p ∣ nrd y` give `αy ∈ p𝒪`. -/
theorem glue_dvd_of_aux (hp2 : p ≠ 2) {a1 a2 a3 : ℤ} (haN : (p : ℤ) ∣ a1 ^ 2 + a2 ^ 2 + a3 ^ 2)
    (ha : ¬ ((p : ℤ) ∣ a1 ∧ (p : ℤ) ∣ a2 ∧ (p : ℤ) ∣ a3)) {β y e : B2} (hβ : star β = -β)
    {ε : ℚ} (hε : ε * ε = 1) (hy0 : y ∈ hurwitz) (he0 : e ∈ hurwitz)
    (hy : pureQ a1 a2 a3 * y = ε • (y * β)) (he : pureQ a1 a2 a3 * e = -(ε • (e * β)))
    {k n : ℤ} (hk : nrd y = k) (hpk : (p : ℤ) ∣ k) (hn : nrd e = n) (hpn : ¬ (p : ℤ) ∣ n) :
    HDvd p (pureQ a1 a2 a3 * y) := by
  have hanti := anticomm_of_hom (star_pureQ a1 a2 a3) hβ hε hy he
  have hu : y * star e ∈ hurwitz := hurwitz.mul_mem hy0 (TauTrack.S73.HurwitzOrbits.star_mem he0)
  have h1 := hdvd_mul_of_anticomm hp2 haN ha hu hanti (n := k * n)
    (by rw [TauTrack.S73.QuaternionOrders.nrd_mul, TauTrack.S73.HurwitzOrbits.nrd_star, hk, hn];
        push_cast; ring)
    (dvd_mul_of_dvd_left hpk n)
  have h2 := h1.mul_right he0
  rw [mul_assoc, mul_assoc, TauTrack.S73.QuaternionOrders.star_mul_eq_nrd, hn, ← mul_assoc,
    QuaternionAlgebra.mul_coe_eq_smul] at h2
  exact HDvd.of_zsmul (isCoprime_of_not_dvd hpn)
    (hurwitz.mul_mem (pureQ_mem _ _ _) hy0) h2

end OddPrime

/-! ## Automatic gluing at a prime dividing both norms -/

section AutoGlue

variable {p : ℕ} [hp : Fact p.Prime]

omit hp in
theorem not_dvd_all_of_not_sq_dvd {a1 a2 a3 N : ℤ} (ha : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = N)
    (hN : ¬ (p : ℤ) ^ 2 ∣ N) : ¬ ((p : ℤ) ∣ a1 ∧ (p : ℤ) ∣ a2 ∧ (p : ℤ) ∣ a3) := by
  rintro ⟨h1, h2, h3⟩
  exact hN (ha ▸ dvd_add (dvd_add (pow_dvd_pow_of_dvd h1 2) (pow_dvd_pow_of_dvd h2 2))
    (pow_dvd_pow_of_dvd h3 2))

/-- `αx − ε xβ` intertwines `α` and `β` with the sign `−ε` when `|a|² = |c|²`, `ε² = 1`. -/
theorem aux_hom {a1 a2 a3 c1 c2 c3 : ℤ}
    (hac : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = c1 ^ 2 + c2 ^ 2 + c3 ^ 2) {ε : ℚ} (hε : ε * ε = 1)
    (x : B2) :
    pureQ a1 a2 a3 * (pureQ a1 a2 a3 * x - ε • (x * pureQ c1 c2 c3)) =
      -(ε • ((pureQ a1 a2 a3 * x - ε • (x * pureQ c1 c2 c3)) * pureQ c1 c2 c3)) := by
  have hac' : (a1 : ℚ) ^ 2 + (a2 : ℚ) ^ 2 + (a3 : ℚ) ^ 2 =
      (c1 : ℚ) ^ 2 + (c2 : ℚ) ^ 2 + (c3 : ℚ) ^ 2 := by exact_mod_cast hac
  ext <;> simp [pureQ]
  · linear_combination x.re * (((c1 : ℚ) ^ 2 + (c2 : ℚ) ^ 2 + (c3 : ℚ) ^ 2) * hε - hac')
  · linear_combination x.imI * (((c1 : ℚ) ^ 2 + (c2 : ℚ) ^ 2 + (c3 : ℚ) ^ 2) * hε - hac')
  · linear_combination x.imJ * (((c1 : ℚ) ^ 2 + (c2 : ℚ) ^ 2 + (c3 : ℚ) ^ 2) * hε - hac')
  · linear_combination x.imK * (((c1 : ℚ) ^ 2 + (c2 : ℚ) ^ 2 + (c3 : ℚ) ^ 2) * hε - hac')

/-- **An auxiliary intertwiner of the other sign with norm prime to `p`**: one of `αx − ε xβ`,
`x ∈ {1, i, j, k}`; otherwise `a_i c_i ≡ 0` for all `i` and one of `a, c` vanishes mod `p`. -/
theorem exists_aux_hom (hp2 : p ≠ 2) {a1 a2 a3 c1 c2 c3 : ℤ}
    (hac : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = c1 ^ 2 + c2 ^ 2 + c3 ^ 2)
    (haN : (p : ℤ) ∣ a1 ^ 2 + a2 ^ 2 + a3 ^ 2)
    (ha : ¬ ((p : ℤ) ∣ a1 ∧ (p : ℤ) ∣ a2 ∧ (p : ℤ) ∣ a3))
    (hc : ¬ ((p : ℤ) ∣ c1 ∧ (p : ℤ) ∣ c2 ∧ (p : ℤ) ∣ c3)) {ε : ℤ} (hε : ε * ε = 1) :
    ∃ e ∈ hurwitz, pureQ a1 a2 a3 * e = -((ε : ℚ) • (e * pureQ c1 c2 c3)) ∧
      ∃ n : ℤ, nrd e = n ∧ ¬ (p : ℤ) ∣ n := by
  have hε' : (ε : ℚ) * ε = 1 := by exact_mod_cast hε
  have hεmem : ∀ z ∈ hurwitz, (ε : ℚ) • z ∈ hurwitz := fun z hz ↦ by
    rw [Int.cast_smul_eq_zsmul ℚ ε z]; exact hurwitz.zsmul_mem hz ε
  by_contra H
  have hdiv : ∀ x : B2, x ∈ hurwitz → ∀ n : ℤ,
      nrd (pureQ a1 a2 a3 * x - (ε : ℚ) • (x * pureQ c1 c2 c3)) = n → (p : ℤ) ∣ n := by
    intro x hx n hn
    by_contra hpn
    exact H ⟨_, hurwitz.sub_mem (hurwitz.mul_mem (pureQ_mem _ _ _) hx)
      (hεmem _ (hurwitz.mul_mem hx (pureQ_mem _ _ _))), aux_hom hac hε' x, n, hn, hpn⟩
  have hA : (a1 : ZMod p) ^ 2 + (a2 : ZMod p) ^ 2 + (a3 : ZMod p) ^ 2 = 0 := by
    have := (zmod_eq_zero_iff _).mpr haN
    push_cast at this
    exact this
  have hC : (c1 : ZMod p) ^ 2 + (c2 : ZMod p) ^ 2 + (c3 : ZMod p) ^ 2 = 0 := by
    have := (zmod_eq_zero_iff _).mpr (hac ▸ haN)
    push_cast at this
    exact this
  have h0 := (zmod_eq_zero_iff _).mpr (hdiv ⟨1, 0, 0, 0⟩ (by simp)
    (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + (c1 ^ 2 + c2 ^ 2 + c3 ^ 2) - 2 * ε * (a1 * c1 + a2 * c2 + a3 * c3))
    (by
      simp [nrd, pureQ]
      linear_combination ((c1 : ℚ) ^ 2 + (c2 : ℚ) ^ 2 + (c3 : ℚ) ^ 2) * hε'))
  have h1 := (zmod_eq_zero_iff _).mpr (hdiv ⟨0, 1, 0, 0⟩ (by simpa using mem_hurwitz_of_int 0 1 0 0)
    (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + (c1 ^ 2 + c2 ^ 2 + c3 ^ 2) - 2 * ε * (a1 * c1 - a2 * c2 - a3 * c3))
    (by
      simp [nrd, pureQ]
      linear_combination ((c1 : ℚ) ^ 2 + (c2 : ℚ) ^ 2 + (c3 : ℚ) ^ 2) * hε'))
  have h2 := (zmod_eq_zero_iff _).mpr (hdiv ⟨0, 0, 1, 0⟩ (by simpa using mem_hurwitz_of_int 0 0 1 0)
    (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + (c1 ^ 2 + c2 ^ 2 + c3 ^ 2) - 2 * ε * (-(a1 * c1) + a2 * c2 - a3 * c3))
    (by
      simp [nrd, pureQ]
      linear_combination ((c1 : ℚ) ^ 2 + (c2 : ℚ) ^ 2 + (c3 : ℚ) ^ 2) * hε'))
  have h3 := (zmod_eq_zero_iff _).mpr (hdiv ⟨0, 0, 0, 1⟩ (by simpa using mem_hurwitz_of_int 0 0 0 1)
    (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + (c1 ^ 2 + c2 ^ 2 + c3 ^ 2) - 2 * ε * (-(a1 * c1) - a2 * c2 + a3 * c3))
    (by
      simp [nrd, pureQ]
      linear_combination ((c1 : ℚ) ^ 2 + (c2 : ℚ) ^ 2 + (c3 : ℚ) ^ 2) * hε'))
  push_cast at h0 h1 h2 h3
  have hεz : (ε : ZMod p) * ε = 1 := by exact_mod_cast congrArg (fun x : ℤ ↦ (x : ZMod p)) hε
  have hεne : (ε : ZMod p) ≠ 0 := by
    intro h; rw [h, zero_mul] at hεz; exact zero_ne_one hεz
  have h4 : (2 * 2 * (ε : ZMod p)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (zmod_two_ne_zero hp2) (zmod_two_ne_zero hp2)) hεne
  have g1 : (2 * 2 * (ε : ZMod p)) * ((a1 : ZMod p) * c1) = 0 := by
    linear_combination -h0 - h1 + 2 * hA + 2 * hC
  have g2 : (2 * 2 * (ε : ZMod p)) * ((a2 : ZMod p) * c2) = 0 := by
    linear_combination -h0 - h2 + 2 * hA + 2 * hC
  have g3 : (2 * 2 * (ε : ZMod p)) * ((a3 : ZMod p) * c3) = 0 := by
    linear_combination -h0 - h3 + 2 * hA + 2 * hC
  rcases isotropic_disjoint_support hA hC ((mul_eq_zero.mp g1).resolve_left h4)
    ((mul_eq_zero.mp g2).resolve_left h4) ((mul_eq_zero.mp g3).resolve_left h4) with
    ⟨z1, z2, z3⟩ | ⟨z1, z2, z3⟩
  · rcases zmod_ne_zero_of_not_dvd ha with h | h | h
    · exact h z1
    · exact h z2
    · exact h z3
  · rcases zmod_ne_zero_of_not_dvd hc with h | h | h
    · exact h z1
    · exact h z2
    · exact h z3

/-- **Lemma P**: at an odd prime `p ∥ |a|² = |c|²`, an intertwiner `y` (either sign) with
`p ∣ nrd y` has `αy ∈ p𝒪`. -/
theorem glue_dvd (hp2 : p ≠ 2) {a1 a2 a3 c1 c2 c3 : ℤ}
    (hac : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = c1 ^ 2 + c2 ^ 2 + c3 ^ 2)
    (haN : (p : ℤ) ∣ a1 ^ 2 + a2 ^ 2 + a3 ^ 2) (hN : ¬ (p : ℤ) ^ 2 ∣ a1 ^ 2 + a2 ^ 2 + a3 ^ 2)
    {ε : ℤ} (hε : ε * ε = 1) {y : B2} (hy0 : y ∈ hurwitz)
    (hy : pureQ a1 a2 a3 * y = (ε : ℚ) • (y * pureQ c1 c2 c3)) {k : ℤ} (hk : nrd y = k)
    (hpk : (p : ℤ) ∣ k) : HDvd p (pureQ a1 a2 a3 * y) := by
  have ha := not_dvd_all_of_not_sq_dvd rfl hN
  have hc := not_dvd_all_of_not_sq_dvd hac.symm hN
  obtain ⟨e, he0, he, n, hn, hpn⟩ := exists_aux_hom hp2 hac haN ha hc hε
  exact glue_dvd_of_aux hp2 haN ha (star_pureQ c1 c2 c3) (by exact_mod_cast hε) hy0 he0 hy he hk
    hpk hn hpn

end AutoGlue

end TauTrack.GrossZagier.TunnellClasses
