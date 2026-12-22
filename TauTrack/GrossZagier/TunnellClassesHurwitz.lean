
import TauTrack.GrossZagier.TunnellClassesOrders
import TauTrack.GrossZagier.GrossHeightTunnellOrders


/-!
For pure Lipschitz quaternions `α, β` and `b` in the Hurwitz order `𝒪` put `y₋ = αb − bβ`. The
coefficient side of the trace identities of `TunnellClassesGenus` is a count of triples
`(α, β, b)` with `nrd α = nrd β = N`, `nrd b = m` and `32 ∣ nrd y₋`
(`docs/TUNNELL-CLASSES-1-2.md`, Section 11). This file holds what is local at `2` and common to
the two classes:

* `Y0 … Y3`, `Glue`: the doubled coordinates `Y = 2y₋` as integer bilinear forms in the
  coordinates of `α, β` and the Hurwitz coordinates `w` of `b`; `Glue` is `8 ∣ Y_i`, `16 ∣ ΣY_i`.
* `exists_nrd_iff_glue`: `32 ∣ nrd(αb − bβ) ⟺ Glue`, i.e. `y₋ ∈ P⁵`, `P = (1 + i)𝒪`
  (`dvd_sum_sq_iff_inP5`: `128 ∣ ΣY_i² ⟺ 8 ∣ Y_i` and `16 ∣ ΣY_i`).
* `glue_shift_left`, `glue_shift_right`, `glue_shift_w`: `Glue` depends on `α, β` modulo the pure
  part `{δ ∈ 4ℤ³ : 8 ∣ Σδ_i}` of `P⁵`, and on `b` modulo `4𝒪`.
* `shell_lattice`: a sublattice `{w : 4 ∣ N·w} = M·ℤ⁴` of `𝒪` with `Mᵀ·G_𝒪·M = G` has the
  representation numbers of the Gram matrix `G`.
* `commSet α β m`, `ncard_commSet_conj`: the set `{b ∈ 𝒪 : nrd b = m, 32 ∣ nrd(αb − bβ)}` and its
  invariance under `(α, β) ↦ (uαu⁻¹, vβv⁻¹)` for units `u, v` of `𝒪`.
* `hurwitzCount N m`: the sum of `#commSet α β m` over the pairs of vectors of norm `N`
  (`vec3 N`); `hurwitzCount_eq_nine`: it is `9` times the sum over one vector in each orbit of
  the rotation `(a₁, a₂, a₃) ↦ (a₃, a₁, a₂)` (conjugation by `ω = (1+i+j+k)/2`);
  `pairCount_flip_left/right`: invariance under conjugation by `i`.

The lattices `{b : αb − bβ ∈ P⁵}` are the two-sided ideals of unit norm of the orders `S`, `U` of
`TunnellClassesOrders`; here they are handled in coordinates. No novelty is claimed.
-/

open Quaternion Matrix

namespace TauTrack.GrossZagier.TunnellClasses

open TauTrack.GrossZagier TauTrack.GrossZagier.TunnellQuaternions
  TauTrack.S73.HurwitzEmbeddings TauTrack.S73.HurwitzClassOne
  TauTrack.GrossZagier.GrossHeightTunnell

/-! ## Doubled coordinates of `αb − bβ` -/

/-- The pure quaternion `a₁ i + a₂ j + a₃ k`. -/
def pureQ (a1 a2 a3 : ℤ) : B2 := ⟨0, a1, a2, a3⟩

/-- Twice the real coordinate of `αb − bβ`, `α = (a₁, a₂, a₃)`, `β = (c₁, c₂, c₃)`,
`b = ofCoord hurB w`. -/
def Y0 (a1 a2 a3 c1 c2 c3 _w0 w1 w2 w3 : ℤ) : ℤ :=
  -(a1 - c1) * (2 * w1 + w3) - (a2 - c2) * (2 * w2 + w3) - (a3 - c3) * w3

/-- Twice the `i`-coordinate of `αb − bβ`. -/
def Y1 (a1 a2 a3 c1 c2 c3 w0 _w1 w2 w3 : ℤ) : ℤ :=
  (a1 - c1) * (2 * w0 + w3) + (a2 + c2) * w3 - (a3 + c3) * (2 * w2 + w3)

/-- Twice the `j`-coordinate of `αb − bβ`. -/
def Y2 (a1 a2 a3 c1 c2 c3 w0 w1 _w2 w3 : ℤ) : ℤ :=
  (a2 - c2) * (2 * w0 + w3) + (a3 + c3) * (2 * w1 + w3) - (a1 + c1) * w3

/-- Twice the `k`-coordinate of `αb − bβ`. -/
def Y3 (a1 a2 a3 c1 c2 c3 w0 w1 w2 w3 : ℤ) : ℤ :=
  (a3 - c3) * (2 * w0 + w3) + (a1 + c1) * (2 * w2 + w3) - (a2 + c2) * (2 * w1 + w3)

/-- Membership of `y` in `P⁵ = 4(1 + i)𝒪` in the doubled coordinates `Y = 2y`. -/
def InP5 (y0 y1 y2 y3 : ℤ) : Prop :=
  (8 : ℤ) ∣ y0 ∧ (8 : ℤ) ∣ y1 ∧ (8 : ℤ) ∣ y2 ∧ (8 : ℤ) ∣ y3 ∧ (16 : ℤ) ∣ y0 + y1 + y2 + y3

instance (y0 y1 y2 y3 : ℤ) : Decidable (InP5 y0 y1 y2 y3) :=
  inferInstanceAs (Decidable ((8 : ℤ) ∣ y0 ∧ (8 : ℤ) ∣ y1 ∧ (8 : ℤ) ∣ y2 ∧ (8 : ℤ) ∣ y3 ∧
    (16 : ℤ) ∣ y0 + y1 + y2 + y3))

/-- `αb − bβ ∈ P⁵`. -/
def Glue (a1 a2 a3 c1 c2 c3 w0 w1 w2 w3 : ℤ) : Prop :=
  InP5 (Y0 a1 a2 a3 c1 c2 c3 w0 w1 w2 w3) (Y1 a1 a2 a3 c1 c2 c3 w0 w1 w2 w3)
    (Y2 a1 a2 a3 c1 c2 c3 w0 w1 w2 w3) (Y3 a1 a2 a3 c1 c2 c3 w0 w1 w2 w3)

instance (a1 a2 a3 c1 c2 c3 w0 w1 w2 w3 : ℤ) : Decidable (Glue a1 a2 a3 c1 c2 c3 w0 w1 w2 w3) :=
  inferInstanceAs (Decidable (InP5 (Y0 a1 a2 a3 c1 c2 c3 w0 w1 w2 w3)
    (Y1 a1 a2 a3 c1 c2 c3 w0 w1 w2 w3) (Y2 a1 a2 a3 c1 c2 c3 w0 w1 w2 w3)
    (Y3 a1 a2 a3 c1 c2 c3 w0 w1 w2 w3)))

theorem pureQ_mul_sub (a1 a2 a3 c1 c2 c3 : ℤ) (w : Fin 4 → ℤ) :
    pureQ a1 a2 a3 * ofCoord hurB w - ofCoord hurB w * pureQ c1 c2 c3 =
      ⟨(Y0 a1 a2 a3 c1 c2 c3 (w 0) (w 1) (w 2) (w 3) : ℚ) / 2,
        (Y1 a1 a2 a3 c1 c2 c3 (w 0) (w 1) (w 2) (w 3) : ℚ) / 2,
        (Y2 a1 a2 a3 c1 c2 c3 (w 0) (w 1) (w 2) (w 3) : ℚ) / 2,
        (Y3 a1 a2 a3 c1 c2 c3 (w 0) (w 1) (w 2) (w 3) : ℚ) / 2⟩ := by
  rw [ofCoord_hurB]
  ext <;> simp [pureQ, Y0, Y1, Y2, Y3] <;> ring

/-- Squares modulo `8`. -/
theorem sq_mod_eight (t : ℤ) :
    (t % 4 = 0 ∧ t ^ 2 % 8 = 0) ∨ (t % 4 = 2 ∧ t ^ 2 % 8 = 4) ∨ (t % 2 = 1 ∧ t ^ 2 % 8 = 1) := by
  have h : t % 8 = 0 ∨ t % 8 = 1 ∨ t % 8 = 2 ∨ t % 8 = 3 ∨ t % 8 = 4 ∨ t % 8 = 5 ∨ t % 8 = 6 ∨
      t % 8 = 7 := by omega
  have h2 : t ^ 2 % 8 = (t % 8) ^ 2 % 8 := by rw [pow_two, pow_two, Int.mul_emod]
  rcases h with h | h | h | h | h | h | h | h <;> rw [h] at h2 <;> norm_num at h2 <;> omega

theorem sq_mod_two (t : ℤ) : t ^ 2 % 2 = t % 2 := by
  rcases Int.emod_two_eq_zero_or_one t with h | h <;> rw [pow_two, Int.mul_emod, h] <;> norm_num

/-- A sum of four squares divisible by `8` has all four terms even. -/
theorem even_of_eight_dvd_sum_sq {a b c d : ℤ} (h : (8 : ℤ) ∣ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) :
    a % 2 = 0 ∧ b % 2 = 0 ∧ c % 2 = 0 ∧ d % 2 = 0 := by
  have ha := sq_mod_eight a
  have hb := sq_mod_eight b
  have hc := sq_mod_eight c
  have hd := sq_mod_eight d
  omega

/-- **`32 ∣ nrd y ⟺ y ∈ P⁵`** in doubled coordinates: `128 ∣ ΣY_i²` iff `8 ∣ Y_i` and
`16 ∣ ΣY_i`. -/
theorem dvd_sum_sq_iff_inP5 (y0 y1 y2 y3 : ℤ) :
    (128 : ℤ) ∣ y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2 ↔ InP5 y0 y1 y2 y3 := by
  constructor
  · intro h
    obtain ⟨h0, h1, h2, h3⟩ := even_of_eight_dvd_sum_sq (Dvd.dvd.trans (by norm_num) h)
    obtain ⟨z0, rfl⟩ : ∃ z, y0 = 2 * z := ⟨y0 / 2, by omega⟩
    obtain ⟨z1, rfl⟩ : ∃ z, y1 = 2 * z := ⟨y1 / 2, by omega⟩
    obtain ⟨z2, rfl⟩ : ∃ z, y2 = 2 * z := ⟨y2 / 2, by omega⟩
    obtain ⟨z3, rfl⟩ : ∃ z, y3 = 2 * z := ⟨y3 / 2, by omega⟩
    have hz : (32 : ℤ) ∣ z0 ^ 2 + z1 ^ 2 + z2 ^ 2 + z3 ^ 2 := by
      have e : (2 * z0) ^ 2 + (2 * z1) ^ 2 + (2 * z2) ^ 2 + (2 * z3) ^ 2 =
          4 * (z0 ^ 2 + z1 ^ 2 + z2 ^ 2 + z3 ^ 2) := by ring
      rw [e] at h
      omega
    obtain ⟨h0, h1, h2, h3⟩ := even_of_eight_dvd_sum_sq (Dvd.dvd.trans (by norm_num) hz)
    obtain ⟨u0, rfl⟩ : ∃ z, z0 = 2 * z := ⟨z0 / 2, by omega⟩
    obtain ⟨u1, rfl⟩ : ∃ z, z1 = 2 * z := ⟨z1 / 2, by omega⟩
    obtain ⟨u2, rfl⟩ : ∃ z, z2 = 2 * z := ⟨z2 / 2, by omega⟩
    obtain ⟨u3, rfl⟩ : ∃ z, z3 = 2 * z := ⟨z3 / 2, by omega⟩
    have hu : (8 : ℤ) ∣ u0 ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2 := by
      have e : (2 * u0) ^ 2 + (2 * u1) ^ 2 + (2 * u2) ^ 2 + (2 * u3) ^ 2 =
          4 * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2 + u3 ^ 2) := by ring
      rw [e] at hz
      omega
    obtain ⟨h0, h1, h2, h3⟩ := even_of_eight_dvd_sum_sq hu
    obtain ⟨v0, rfl⟩ : ∃ z, u0 = 2 * z := ⟨u0 / 2, by omega⟩
    obtain ⟨v1, rfl⟩ : ∃ z, u1 = 2 * z := ⟨u1 / 2, by omega⟩
    obtain ⟨v2, rfl⟩ : ∃ z, u2 = 2 * z := ⟨u2 / 2, by omega⟩
    obtain ⟨v3, rfl⟩ : ∃ z, u3 = 2 * z := ⟨u3 / 2, by omega⟩
    have hv : (2 : ℤ) ∣ v0 ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2 := by
      have e : (2 * v0) ^ 2 + (2 * v1) ^ 2 + (2 * v2) ^ 2 + (2 * v3) ^ 2 =
          4 * (v0 ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2) := by ring
      rw [e] at hu
      omega
    have p0 := sq_mod_two v0
    have p1 := sq_mod_two v1
    have p2 := sq_mod_two v2
    have p3 := sq_mod_two v3
    unfold InP5
    omega
  · rintro ⟨⟨v0, rfl⟩, ⟨v1, rfl⟩, ⟨v2, rfl⟩, ⟨v3, rfl⟩, h⟩
    have e : (8 * v0) ^ 2 + (8 * v1) ^ 2 + (8 * v2) ^ 2 + (8 * v3) ^ 2 =
        64 * (v0 ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2) := by ring
    rw [e]
    have p0 := sq_mod_two v0
    have p1 := sq_mod_two v1
    have p2 := sq_mod_two v2
    have p3 := sq_mod_two v3
    omega

/-- **`32 ∣ nrd(αb − bβ)` is the lattice condition `Glue`.** -/
theorem exists_nrd_iff_glue (a1 a2 a3 c1 c2 c3 : ℤ) (w : Fin 4 → ℤ) :
    (∃ k : ℤ, nrd (pureQ a1 a2 a3 * ofCoord hurB w - ofCoord hurB w * pureQ c1 c2 c3) = 32 * k) ↔
      Glue a1 a2 a3 c1 c2 c3 (w 0) (w 1) (w 2) (w 3) := by
  rw [Glue, ← dvd_sum_sq_iff_inP5, pureQ_mul_sub]
  set y0 := Y0 a1 a2 a3 c1 c2 c3 (w 0) (w 1) (w 2) (w 3)
  set y1 := Y1 a1 a2 a3 c1 c2 c3 (w 0) (w 1) (w 2) (w 3)
  set y2 := Y2 a1 a2 a3 c1 c2 c3 (w 0) (w 1) (w 2) (w 3)
  set y3 := Y3 a1 a2 a3 c1 c2 c3 (w 0) (w 1) (w 2) (w 3)
  have hn : nrd (⟨(y0 : ℚ) / 2, (y1 : ℚ) / 2, (y2 : ℚ) / 2, (y3 : ℚ) / 2⟩ : B2) =
      ((y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2 : ℤ) : ℚ) / 4 := by
    simp only [nrd]
    push_cast
    ring
  rw [hn]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have : ((y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2 : ℤ) : ℚ) = ((128 * k : ℤ) : ℚ) := by
      push_cast
      push_cast at hk
      linarith
    exact_mod_cast this
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [hk]
    push_cast
    ring

/-! ## `Glue` modulo `P⁵` and modulo `4𝒪` -/

theorem glue_shift_left (a1 a2 a3 c1 c2 c3 d1 d2 d3 w0 w1 w2 w3 : ℤ)
    (hd : (2 : ℤ) ∣ d1 + d2 + d3) :
    Glue (a1 + 4 * d1) (a2 + 4 * d2) (a3 + 4 * d3) c1 c2 c3 w0 w1 w2 w3 ↔
      Glue a1 a2 a3 c1 c2 c3 w0 w1 w2 w3 := by
  obtain ⟨e, he⟩ := hd
  obtain rfl : d3 = 2 * e - d1 - d2 := by omega
  obtain ⟨z0, z1, z2, z3, zz, h0, h1, h2, h3, hz⟩ : ∃ z0 z1 z2 z3 zz : ℤ,
      Y0 (a1 + 4 * d1) (a2 + 4 * d2) (a3 + 4 * (2 * e - d1 - d2)) c1 c2 c3 w0 w1 w2 w3 =
        Y0 a1 a2 a3 c1 c2 c3 w0 w1 w2 w3 + 8 * z0 ∧
      Y1 (a1 + 4 * d1) (a2 + 4 * d2) (a3 + 4 * (2 * e - d1 - d2)) c1 c2 c3 w0 w1 w2 w3 =
        Y1 a1 a2 a3 c1 c2 c3 w0 w1 w2 w3 + 8 * z1 ∧
      Y2 (a1 + 4 * d1) (a2 + 4 * d2) (a3 + 4 * (2 * e - d1 - d2)) c1 c2 c3 w0 w1 w2 w3 =
        Y2 a1 a2 a3 c1 c2 c3 w0 w1 w2 w3 + 8 * z2 ∧
      Y3 (a1 + 4 * d1) (a2 + 4 * d2) (a3 + 4 * (2 * e - d1 - d2)) c1 c2 c3 w0 w1 w2 w3 =
        Y3 a1 a2 a3 c1 c2 c3 w0 w1 w2 w3 + 8 * z3 ∧ z0 + z1 + z2 + z3 = 2 * zz :=
    ⟨-d1 * w1 - d2 * w2 - e * w3,
      d1 * w0 + d1 * w2 + d1 * w3 + d2 * w2 + d2 * w3 - 2 * e * w2 - e * w3,
      -d1 * w1 - d1 * w3 + d2 * w0 - d2 * w1 + 2 * e * w1 + e * w3,
      -d1 * w0 + d1 * w2 - d2 * w0 - d2 * w1 - d2 * w3 + 2 * e * w0 + e * w3,
      -d1 * w1 + d1 * w2 - d2 * w1 + e * w0 + e * w1 - e * w2,
      by simp only [Y0]; ring, by simp only [Y1]; ring, by simp only [Y2]; ring,
      by simp only [Y3]; ring, by ring⟩
  unfold Glue InP5
  rw [h0, h1, h2, h3]
  constructor <;> rintro ⟨g0, g1, g2, g3, g4⟩ <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem glue_shift_right (a1 a2 a3 c1 c2 c3 d1 d2 d3 w0 w1 w2 w3 : ℤ)
    (hd : (2 : ℤ) ∣ d1 + d2 + d3) :
    Glue a1 a2 a3 (c1 + 4 * d1) (c2 + 4 * d2) (c3 + 4 * d3) w0 w1 w2 w3 ↔
      Glue a1 a2 a3 c1 c2 c3 w0 w1 w2 w3 := by
  obtain ⟨e, he⟩ := hd
  obtain rfl : d3 = 2 * e - d1 - d2 := by omega
  obtain ⟨z0, z1, z2, z3, zz, h0, h1, h2, h3, hz⟩ : ∃ z0 z1 z2 z3 zz : ℤ,
      Y0 a1 a2 a3 (c1 + 4 * d1) (c2 + 4 * d2) (c3 + 4 * (2 * e - d1 - d2)) w0 w1 w2 w3 =
        Y0 a1 a2 a3 c1 c2 c3 w0 w1 w2 w3 + 8 * z0 ∧
      Y1 a1 a2 a3 (c1 + 4 * d1) (c2 + 4 * d2) (c3 + 4 * (2 * e - d1 - d2)) w0 w1 w2 w3 =
        Y1 a1 a2 a3 c1 c2 c3 w0 w1 w2 w3 + 8 * z1 ∧
      Y2 a1 a2 a3 (c1 + 4 * d1) (c2 + 4 * d2) (c3 + 4 * (2 * e - d1 - d2)) w0 w1 w2 w3 =
        Y2 a1 a2 a3 c1 c2 c3 w0 w1 w2 w3 + 8 * z2 ∧
      Y3 a1 a2 a3 (c1 + 4 * d1) (c2 + 4 * d2) (c3 + 4 * (2 * e - d1 - d2)) w0 w1 w2 w3 =
        Y3 a1 a2 a3 c1 c2 c3 w0 w1 w2 w3 + 8 * z3 ∧ z0 + z1 + z2 + z3 = 2 * zz :=
    ⟨d1 * w1 + d2 * w2 + e * w3,
      -d1 * w0 + d1 * w2 + d2 * w2 + d2 * w3 - 2 * e * w2 - e * w3,
      -d1 * w1 - d1 * w3 - d2 * w0 - d2 * w1 - d2 * w3 + 2 * e * w1 + e * w3,
      d1 * w0 + d1 * w2 + d1 * w3 + d2 * w0 - d2 * w1 - 2 * e * w0 - e * w3,
      d1 * w2 - d2 * w1 + d2 * w2 - e * w0 + e * w1 - e * w2,
      by simp only [Y0]; ring, by simp only [Y1]; ring, by simp only [Y2]; ring,
      by simp only [Y3]; ring, by ring⟩
  unfold Glue InP5
  rw [h0, h1, h2, h3]
  constructor <;> rintro ⟨g0, g1, g2, g3, g4⟩ <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- `Glue` depends on `b` modulo `4𝒪` when `α ≡ β (mod 2)`. -/
theorem glue_shift_w (a1 a2 a3 f1 f2 f3 w0 w1 w2 w3 v0 v1 v2 v3 : ℤ) :
    Glue a1 a2 a3 (a1 + 2 * f1) (a2 + 2 * f2) (a3 + 2 * f3) (w0 + 4 * v0) (w1 + 4 * v1)
        (w2 + 4 * v2) (w3 + 4 * v3) ↔
      Glue a1 a2 a3 (a1 + 2 * f1) (a2 + 2 * f2) (a3 + 2 * f3) w0 w1 w2 w3 := by
  obtain ⟨z0, z1, z2, z3, zz, h0, h1, h2, h3, hz⟩ : ∃ z0 z1 z2 z3 zz : ℤ,
      Y0 a1 a2 a3 (a1 + 2 * f1) (a2 + 2 * f2) (a3 + 2 * f3) (w0 + 4 * v0) (w1 + 4 * v1)
          (w2 + 4 * v2) (w3 + 4 * v3) =
        Y0 a1 a2 a3 (a1 + 2 * f1) (a2 + 2 * f2) (a3 + 2 * f3) w0 w1 w2 w3 + 8 * z0 ∧
      Y1 a1 a2 a3 (a1 + 2 * f1) (a2 + 2 * f2) (a3 + 2 * f3) (w0 + 4 * v0) (w1 + 4 * v1)
          (w2 + 4 * v2) (w3 + 4 * v3) =
        Y1 a1 a2 a3 (a1 + 2 * f1) (a2 + 2 * f2) (a3 + 2 * f3) w0 w1 w2 w3 + 8 * z1 ∧
      Y2 a1 a2 a3 (a1 + 2 * f1) (a2 + 2 * f2) (a3 + 2 * f3) (w0 + 4 * v0) (w1 + 4 * v1)
          (w2 + 4 * v2) (w3 + 4 * v3) =
        Y2 a1 a2 a3 (a1 + 2 * f1) (a2 + 2 * f2) (a3 + 2 * f3) w0 w1 w2 w3 + 8 * z2 ∧
      Y3 a1 a2 a3 (a1 + 2 * f1) (a2 + 2 * f2) (a3 + 2 * f3) (w0 + 4 * v0) (w1 + 4 * v1)
          (w2 + 4 * v2) (w3 + 4 * v3) =
        Y3 a1 a2 a3 (a1 + 2 * f1) (a2 + 2 * f2) (a3 + 2 * f3) w0 w1 w2 w3 + 8 * z3 ∧
      z0 + z1 + z2 + z3 = 2 * zz :=
    ⟨2 * f1 * v1 + f1 * v3 + 2 * f2 * v2 + f2 * v3 + f3 * v3,
      a2 * v3 - 2 * a3 * v2 - a3 * v3 - 2 * f1 * v0 - f1 * v3 + f2 * v3 - 2 * f3 * v2 - f3 * v3,
      -a1 * v3 + 2 * a3 * v1 + a3 * v3 - f1 * v3 - 2 * f2 * v0 - f2 * v3 + 2 * f3 * v1 + f3 * v3,
      2 * a1 * v2 + a1 * v3 - 2 * a2 * v1 - a2 * v3 + 2 * f1 * v2 + f1 * v3 - 2 * f2 * v1 -
        f2 * v3 - 2 * f3 * v0 - f3 * v3,
      a1 * v2 - a2 * v1 + a3 * v1 - a3 * v2 - f1 * v0 + f1 * v1 + f1 * v2 - f2 * v0 - f2 * v1 +
        f2 * v2 - f3 * v0 + f3 * v1 - f3 * v2,
      by simp only [Y0]; ring, by simp only [Y1]; ring, by simp only [Y2]; ring,
      by simp only [Y3]; ring, by ring⟩
  unfold Glue InP5
  rw [h0, h1, h2, h3]
  constructor <;> rintro ⟨g0, g1, g2, g3, g4⟩ <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-! ## Sublattices of the Hurwitz order and their shells -/

/-- The Gram matrix of `2·nrd` on the Hurwitz order in the basis `hurB`. -/
def hurGram : Matrix (Fin 4) (Fin 4) ℤ := !![2, 0, 0, 1; 0, 2, 0, 1; 0, 0, 2, 1; 1, 1, 1, 2]

theorem two_mul_nrd_hurB (w : Fin 4 → ℤ) :
    (2 * nrd (ofCoord hurB w) : ℚ) = ((w ᵥ* hurGram ⬝ᵥ w : ℤ) : ℚ) := by
  rw [ofCoord_hurB]
  simp [nrd, hurGram, Matrix.vecMul, dotProduct, Fin.sum_univ_four]
  ring

theorem ofCoord_hurB_injective : Function.Injective (ofCoord hurB) := by
  intro x y h
  rw [ofCoord_hurB, ofCoord_hurB] at h
  have h0 := congrArg QuaternionAlgebra.re h
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  have h3 := congrArg QuaternionAlgebra.imK h
  simp only at h0 h1 h2 h3
  have e3 : (x 3 : ℚ) = y 3 := by linarith
  have e0 : (x 0 : ℚ) = y 0 := by linarith
  have e1 : (x 1 : ℚ) = y 1 := by linarith
  have e2 : (x 2 : ℚ) = y 2 := by linarith
  funext i
  fin_cases i
  · exact_mod_cast e0
  · exact_mod_cast e1
  · exact_mod_cast e2
  · exact_mod_cast e3

/-- The elements of the Hurwitz order whose `hurB`-coordinates are the columns of `M`. -/
def latBasis (M : Matrix (Fin 4) (Fin 4) ℤ) : Fin 4 → B2 := fun j ↦ ofCoord hurB fun i ↦ M i j

theorem ofCoord_latBasis (M : Matrix (Fin 4) (Fin 4) ℤ) (z : Fin 4 → ℤ) :
    ofCoord (latBasis M) z = ofCoord hurB (M *ᵥ z) := by
  simp only [ofCoord, latBasis, Matrix.mulVec, dotProduct, Finset.smul_sum, smul_smul,
    Int.cast_sum, Int.cast_mul, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm]

theorem lat_iff_exists (M Nm : Matrix (Fin 4) (Fin 4) ℤ)
    (h1 : M * Nm = Matrix.diagonal fun _ ↦ (4 : ℤ))
    (h2 : Nm * M = Matrix.diagonal fun _ ↦ (4 : ℤ)) (w : Fin 4 → ℤ) :
    (∀ i, (4 : ℤ) ∣ (Nm *ᵥ w) i) ↔ ∃ z : Fin 4 → ℤ, w = M *ᵥ z := by
  constructor
  · intro h
    choose z hz using h
    refine ⟨z, ?_⟩
    have e : (M * Nm) *ᵥ w = M *ᵥ (Nm *ᵥ w) := (Matrix.mulVec_mulVec w M Nm).symm
    have e2 : Nm *ᵥ w = (4 : ℤ) • z := by
      funext i
      rw [hz i]
      simp
    rw [h1, e2, Matrix.mulVec_smul] at e
    funext i
    have ei := congrFun e i
    rw [Matrix.mulVec_diagonal] at ei
    simp only [Pi.smul_apply, smul_eq_mul] at ei
    omega
  · rintro ⟨z, rfl⟩ i
    rw [Matrix.mulVec_mulVec, h2, Matrix.mulVec_diagonal]
    exact ⟨z i, rfl⟩

/-- **The shells of a sublattice of the Hurwitz order.** If `{w : 4 ∣ N·w} = M·ℤ⁴` and
`Mᵀ·hurGram·M = G`, the elements of reduced norm `m` of the sublattice are counted by the
representation number of `2m` by `G`. -/
theorem shell_lattice (G : Matrix (Fin 4) (Fin 4) ℤ) (hG : G.IsSymm)
    (M Nm : Matrix (Fin 4) (Fin 4) ℤ) (h1 : M * Nm = Matrix.diagonal fun _ ↦ (4 : ℤ))
    (h2 : Nm * M = Matrix.diagonal fun _ ↦ (4 : ℤ)) (h3 : Mᵀ * hurGram * M = G) (m : ℕ) :
    {b : B2 | (∃ w : Fin 4 → ℤ, b = ofCoord hurB w ∧ ∀ i, (4 : ℤ) ∣ (Nm *ᵥ w) i) ∧
        nrd b = m}.ncard =
      (TauCeti.IntegralLattice.ofGramMatrix (Pi.basisFun ℚ (Fin 4)) G hG).representationNumber
        (2 * m) := by
  rw [repNum_eq_ncard_of_basis G hG (latBasis M) (Set.range (ofCoord (latBasis M))) rfl ?_ ?_ m]
  · congr 1
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    refine and_congr_left fun _ ↦ ?_
    constructor
    · rintro ⟨w, rfl, hw⟩
      obtain ⟨z, rfl⟩ := (lat_iff_exists M Nm h1 h2 w).mp hw
      exact ⟨z, ofCoord_latBasis M z⟩
    · rintro ⟨z, rfl⟩
      exact ⟨M *ᵥ z, ofCoord_latBasis M z, (lat_iff_exists M Nm h1 h2 _).mpr ⟨z, rfl⟩⟩
  · intro x y h
    rw [ofCoord_latBasis, ofCoord_latBasis] at h
    have h' := ofCoord_hurB_injective h
    have e := congrArg (fun v ↦ Nm *ᵥ v) h'
    simp only [Matrix.mulVec_mulVec, h2] at e
    funext i
    have ei := congrFun e i
    rw [Matrix.mulVec_diagonal, Matrix.mulVec_diagonal] at ei
    omega
  · intro x
    rw [ofCoord_latBasis, two_mul_nrd_hurB, ← h3, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul,
      Matrix.vecMul_transpose, Matrix.dotProduct_mulVec]

/-! ## The sets `{b ∈ 𝒪 : nrd b = m, 32 ∣ nrd(αb − bβ)}` -/

/-- The elements `b` of the Hurwitz order of reduced norm `m` with `32 ∣ nrd(αb − bβ)`. -/
def commSet (α β : B2) (m : ℕ) : Set B2 :=
  {b | b ∈ hurwitz ∧ nrd b = m ∧ ∃ k : ℤ, nrd (α * b - b * β) = 32 * k}

/-- `commSet` in Hurwitz coordinates, as a sublattice shell. -/
theorem commSet_pureQ (a1 a2 a3 c1 c2 c3 : ℤ) (m : ℕ) :
    commSet (pureQ a1 a2 a3) (pureQ c1 c2 c3) m =
      {b : B2 | (∃ w : Fin 4 → ℤ, b = ofCoord hurB w ∧
        Glue a1 a2 a3 c1 c2 c3 (w 0) (w 1) (w 2) (w 3)) ∧ nrd b = m} := by
  ext b
  simp only [commSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨w, rfl⟩, hm, hk⟩
    exact ⟨⟨w, rfl, (exists_nrd_iff_glue a1 a2 a3 c1 c2 c3 w).mp hk⟩, hm⟩
  · rintro ⟨⟨w, rfl, hw⟩, hm⟩
    exact ⟨⟨w, rfl⟩, hm, (exists_nrd_iff_glue a1 a2 a3 c1 c2 c3 w).mpr hw⟩

/-- **Conjugation by units.** For `u, v` of reduced norm `1` in the Hurwitz order with inverses
`u', v'` there, `b ↦ u·b·v'` maps `commSet α β m` onto `commSet (uαu') (vβv') m`. -/
theorem ncard_commSet_conj {u u' v v' : B2} (hu : u ∈ hurwitz) (hu' : u' ∈ hurwitz)
    (hv : v ∈ hurwitz) (hv' : v' ∈ hurwitz) (huu : u * u' = 1) (hu'u : u' * u = 1)
    (hvv : v * v' = 1) (hv'v : v' * v = 1) (nu : nrd u = 1) (nu' : nrd u' = 1) (nv : nrd v = 1)
    (nv' : nrd v' = 1) (α β : B2) (m : ℕ) :
    (commSet (u * α * u') (v * β * v') m).ncard = (commSet α β m).ncard := by
  have key : ∀ b : B2, u * α * u' * (u * b * v') - u * b * v' * (v * β * v') =
      u * (α * b - b * β) * v' := by
    intro b
    have e1 : u * α * u' * (u * b * v') = u * α * (u' * u) * b * v' := by simp only [mul_assoc]
    have e2 : u * b * v' * (v * β * v') = u * b * (v' * v) * β * v' := by simp only [mul_assoc]
    rw [e1, e2, hu'u, hv'v]
    simp only [mul_one, mul_sub, sub_mul, mul_assoc]
  have back : ∀ b : B2, u * (u' * b * v) * v' = b := by
    intro b
    have e : u * (u' * b * v) * v' = (u * u') * b * (v * v') := by simp only [mul_assoc]
    rw [e, huu, hvv, one_mul, mul_one]
  have hinj : Function.Injective fun b : B2 ↦ u * b * v' := by
    intro b b' h
    have h' := congrArg (fun x ↦ u' * x * v) h
    simp only at h'
    have e : ∀ x : B2, u' * (u * x * v') * v = (u' * u) * x * (v' * v) := by
      intro x; simp only [mul_assoc]
    rw [e, e, hu'u, hv'v] at h'
    simpa using h'
  rw [← Set.ncard_image_of_injective (commSet α β m) hinj]
  congr 1
  ext b
  simp only [Set.mem_image, commSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hb, hm, k, hk⟩
    refine ⟨u' * b * v, ⟨hurwitz.mul_mem (hurwitz.mul_mem hu' hb) hv, ?_, k, ?_⟩, back b⟩
    · rw [nrd_mul_B2', nrd_mul_B2', hm, nu', nv, one_mul, mul_one]
    · have e := key (u' * b * v)
      rw [back b] at e
      rw [e, nrd_mul_B2', nrd_mul_B2', nu, nv', one_mul, mul_one] at hk
      exact hk
  · rintro ⟨b, ⟨hb, hm, k, hk⟩, rfl⟩
    refine ⟨hurwitz.mul_mem (hurwitz.mul_mem hu hb) hv', ?_, k, ?_⟩
    · rw [nrd_mul_B2', nrd_mul_B2', hm, nu, nv', one_mul, mul_one]
    · rw [key, nrd_mul_B2', nrd_mul_B2', hk, nu, nv', one_mul, mul_one]

/-! ## Lattices by congruences, in a form the kernel can evaluate -/

/-- The lattice `{w : 4 ∣ N·w}`, written out. -/
def lat (Nm : Matrix (Fin 4) (Fin 4) ℤ) (w0 w1 w2 w3 : ℤ) : Prop :=
  (4 : ℤ) ∣ Nm 0 0 * w0 + Nm 0 1 * w1 + Nm 0 2 * w2 + Nm 0 3 * w3 ∧
  (4 : ℤ) ∣ Nm 1 0 * w0 + Nm 1 1 * w1 + Nm 1 2 * w2 + Nm 1 3 * w3 ∧
  (4 : ℤ) ∣ Nm 2 0 * w0 + Nm 2 1 * w1 + Nm 2 2 * w2 + Nm 2 3 * w3 ∧
  (4 : ℤ) ∣ Nm 3 0 * w0 + Nm 3 1 * w1 + Nm 3 2 * w2 + Nm 3 3 * w3

instance (Nm : Matrix (Fin 4) (Fin 4) ℤ) (w0 w1 w2 w3 : ℤ) : Decidable (lat Nm w0 w1 w2 w3) :=
  inferInstanceAs (Decidable (
    (4 : ℤ) ∣ Nm 0 0 * w0 + Nm 0 1 * w1 + Nm 0 2 * w2 + Nm 0 3 * w3 ∧
    (4 : ℤ) ∣ Nm 1 0 * w0 + Nm 1 1 * w1 + Nm 1 2 * w2 + Nm 1 3 * w3 ∧
    (4 : ℤ) ∣ Nm 2 0 * w0 + Nm 2 1 * w1 + Nm 2 2 * w2 + Nm 2 3 * w3 ∧
    (4 : ℤ) ∣ Nm 3 0 * w0 + Nm 3 1 * w1 + Nm 3 2 * w2 + Nm 3 3 * w3))

theorem lat_iff_mulVec (Nm : Matrix (Fin 4) (Fin 4) ℤ) (w : Fin 4 → ℤ) :
    lat Nm (w 0) (w 1) (w 2) (w 3) ↔ ∀ i, (4 : ℤ) ∣ (Nm *ᵥ w) i := by
  constructor
  · rintro ⟨h0, h1, h2, h3⟩ i
    fin_cases i
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using h0
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using h1
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using h2
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using h3
  · intro h
    exact ⟨by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using h 0,
      by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using h 1,
      by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using h 2,
      by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using h 3⟩

private theorem dvd4_shift (a b c d w0 w1 w2 w3 v0 v1 v2 v3 : ℤ) :
    (4 : ℤ) ∣ a * (w0 + 4 * v0) + b * (w1 + 4 * v1) + c * (w2 + 4 * v2) + d * (w3 + 4 * v3) ↔
      (4 : ℤ) ∣ a * w0 + b * w1 + c * w2 + d * w3 := by
  have e : a * (w0 + 4 * v0) + b * (w1 + 4 * v1) + c * (w2 + 4 * v2) + d * (w3 + 4 * v3) =
      (a * w0 + b * w1 + c * w2 + d * w3) + 4 * (a * v0 + b * v1 + c * v2 + d * v3) := by ring
  rw [e]
  exact Int.dvd_add_left (dvd_mul_right 4 _)

theorem lat_shift (Nm : Matrix (Fin 4) (Fin 4) ℤ) (w0 w1 w2 w3 v0 v1 v2 v3 : ℤ) :
    lat Nm (w0 + 4 * v0) (w1 + 4 * v1) (w2 + 4 * v2) (w3 + 4 * v3) ↔ lat Nm w0 w1 w2 w3 := by
  unfold lat
  simp only [dvd4_shift]

/-! ## The count over all pairs of vectors of norm `N` -/

/-- The integer vectors of norm `N` in `ℤ³`: the pure elements of reduced norm `N` of the
Hurwitz order. -/
def vec3 (N : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N).filter
    fun a ↦ a.1 ^ 2 + a.2.1 ^ 2 + a.2.2 ^ 2 = N

theorem mem_vec3 {N : ℕ} {a : ℤ × ℤ × ℤ} :
    a ∈ vec3 N ↔ a.1 ^ 2 + a.2.1 ^ 2 + a.2.2 ^ 2 = N := by
  simp only [vec3, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, and_iff_right_iff_imp]
  intro h
  have b1 : a.1 ^ 2 ≤ N := by nlinarith [sq_nonneg a.2.1, sq_nonneg a.2.2]
  have b2 : a.2.1 ^ 2 ≤ N := by nlinarith [sq_nonneg a.1, sq_nonneg a.2.2]
  have b3 : a.2.2 ^ 2 ≤ N := by nlinarith [sq_nonneg a.1, sq_nonneg a.2.1]
  have key : ∀ t : ℤ, t ^ 2 ≤ N → -(N : ℤ) ≤ t ∧ t ≤ N := by
    intro t ht
    constructor <;> nlinarith [sq_nonneg (t - 1), sq_nonneg (t + 1)]
  exact ⟨key _ b1, key _ b2, key _ b3⟩

/-- **The count of (H)**: the triples `(α, β, b)` with `α, β` pure of reduced norm `N`, `b` in
the Hurwitz order of reduced norm `m`, and `32 ∣ nrd(αb − bβ)`. -/
noncomputable def hurwitzCount (N m : ℕ) : ℕ :=
  ∑ a ∈ vec3 N, ∑ c ∈ vec3 N,
    (commSet (pureQ a.1 a.2.1 a.2.2) (pureQ c.1 c.2.1 c.2.2) m).ncard

/-! ## Units of the Hurwitz order and the symmetries of the count -/

/-- `ω = (1 + i + j + k)/2`. -/
def omegaQ : B2 := ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩

/-- `ω⁻¹ = (1 − i − j − k)/2`. -/
def omegaQ' : B2 := ⟨1 / 2, -1 / 2, -1 / 2, -1 / 2⟩

theorem omegaQ_mem : omegaQ ∈ hurwitz :=
  ⟨![0, 0, 0, 1], by rw [ofCoord_hurB]; ext <;> simp [omegaQ]⟩

theorem omegaQ'_mem : omegaQ' ∈ hurwitz :=
  ⟨![1, 0, 0, -1], by rw [ofCoord_hurB]; ext <;> norm_num [omegaQ']⟩

theorem omegaQ_mul : omegaQ * omegaQ' = 1 := by
  ext <;> simp [omegaQ, omegaQ'] <;> norm_num

theorem omegaQ'_mul : omegaQ' * omegaQ = 1 := by
  ext <;> simp [omegaQ, omegaQ'] <;> norm_num

theorem nrd_omegaQ : nrd omegaQ = 1 := by simp [nrd, omegaQ]; norm_num

theorem nrd_omegaQ' : nrd omegaQ' = 1 := by simp [nrd, omegaQ']; norm_num

theorem omegaQ_conj (a1 a2 a3 : ℤ) : omegaQ * pureQ a1 a2 a3 * omegaQ' = pureQ a3 a1 a2 := by
  ext <;> simp [omegaQ, omegaQ', pureQ] <;> ring

/-- `i` and `−i`. -/
def iQ : B2 := ⟨0, 1, 0, 0⟩

/-- `i⁻¹ = −i`. -/
def iQ' : B2 := ⟨0, -1, 0, 0⟩

theorem iQ_mem : iQ ∈ hurwitz := by simpa [iQ] using mem_hurwitz_of_int 0 1 0 0

theorem iQ'_mem : iQ' ∈ hurwitz := by simpa [iQ'] using mem_hurwitz_of_int 0 (-1) 0 0

theorem iQ_mul : iQ * iQ' = 1 := by ext <;> simp [iQ, iQ']

theorem iQ'_mul : iQ' * iQ = 1 := by ext <;> simp [iQ, iQ']

theorem nrd_iQ : nrd iQ = 1 := by simp [nrd, iQ]

theorem nrd_iQ' : nrd iQ' = 1 := by simp [nrd, iQ']

theorem iQ_conj (a1 a2 a3 : ℤ) : iQ * pureQ a1 a2 a3 * iQ' = pureQ a1 (-a2) (-a3) := by
  ext <;> simp [iQ, iQ', pureQ]

private theorem one_mem_h : (1 : B2) ∈ hurwitz := hurwitz.one_mem

private theorem nrd_one' : nrd (1 : B2) = 1 := by simp [nrd]

/-- The cyclic rotation `(a₁, a₂, a₃) ↦ (a₃, a₁, a₂)`: conjugation by `ω`. -/
def rot : (ℤ × ℤ × ℤ) ≃ (ℤ × ℤ × ℤ) where
  toFun a := (a.2.2, a.1, a.2.1)
  invFun a := (a.2.1, a.2.2, a.1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem rot_mem_vec3 {N : ℕ} (a : ℤ × ℤ × ℤ) : a ∈ vec3 N ↔ rot a ∈ vec3 N := by
  simp only [mem_vec3, rot, Equiv.coe_fn_mk]
  constructor <;> intro h <;> linarith

/-- The count for one pair `(α, β)`. -/
noncomputable def pairCount (m : ℕ) (a c : ℤ × ℤ × ℤ) : ℕ :=
  (commSet (pureQ a.1 a.2.1 a.2.2) (pureQ c.1 c.2.1 c.2.2) m).ncard

theorem pairCount_rot_left (m : ℕ) (a c : ℤ × ℤ × ℤ) :
    pairCount m (rot a) c = pairCount m a c := by
  have h := ncard_commSet_conj omegaQ_mem omegaQ'_mem one_mem_h one_mem_h omegaQ_mul omegaQ'_mul
    (one_mul 1) (one_mul 1) nrd_omegaQ nrd_omegaQ' nrd_one' nrd_one' (pureQ a.1 a.2.1 a.2.2)
    (pureQ c.1 c.2.1 c.2.2) m
  rw [omegaQ_conj, one_mul, mul_one] at h
  exact h

theorem pairCount_rot_right (m : ℕ) (a c : ℤ × ℤ × ℤ) :
    pairCount m a (rot c) = pairCount m a c := by
  have h := ncard_commSet_conj one_mem_h one_mem_h omegaQ_mem omegaQ'_mem (one_mul 1) (one_mul 1)
    omegaQ_mul omegaQ'_mul nrd_one' nrd_one' nrd_omegaQ nrd_omegaQ' (pureQ a.1 a.2.1 a.2.2)
    (pureQ c.1 c.2.1 c.2.2) m
  rw [omegaQ_conj, one_mul, mul_one] at h
  exact h

/-- The reflection `(a₁, a₂, a₃) ↦ (a₁, −a₂, −a₃)`: conjugation by `i`. -/
def flipI : (ℤ × ℤ × ℤ) ≃ (ℤ × ℤ × ℤ) where
  toFun a := (a.1, -a.2.1, -a.2.2)
  invFun a := (a.1, -a.2.1, -a.2.2)
  left_inv a := by simp
  right_inv a := by simp

theorem flipI_mem_vec3 {N : ℕ} (a : ℤ × ℤ × ℤ) : a ∈ vec3 N ↔ flipI a ∈ vec3 N := by
  simp only [mem_vec3, flipI, Equiv.coe_fn_mk, neg_sq]

theorem pairCount_flip_left (m : ℕ) (a c : ℤ × ℤ × ℤ) :
    pairCount m (flipI a) c = pairCount m a c := by
  have h := ncard_commSet_conj iQ_mem iQ'_mem one_mem_h one_mem_h iQ_mul iQ'_mul
    (one_mul 1) (one_mul 1) nrd_iQ nrd_iQ' nrd_one' nrd_one' (pureQ a.1 a.2.1 a.2.2)
    (pureQ c.1 c.2.1 c.2.2) m
  rw [iQ_conj, one_mul, mul_one] at h
  exact h

theorem pairCount_flip_right (m : ℕ) (a c : ℤ × ℤ × ℤ) :
    pairCount m a (flipI c) = pairCount m a c := by
  have h := ncard_commSet_conj one_mem_h one_mem_h iQ_mem iQ'_mem (one_mul 1) (one_mul 1)
    iQ_mul iQ'_mul nrd_one' nrd_one' nrd_iQ nrd_iQ' (pureQ a.1 a.2.1 a.2.2)
    (pureQ c.1 c.2.1 c.2.2) m
  rw [iQ_conj, one_mul, mul_one] at h
  exact h

/-- **A rotation-invariant sum over the vectors of norm `N`** is three times the sum over the
vectors satisfying `P`, when exactly one of `a`, `rot a`, `rot (rot a)` satisfies `P`. -/
theorem sum_vec3_rot {N : ℕ} (P : ℤ × ℤ × ℤ → Prop) [DecidablePred P]
    (hP : ∀ a ∈ vec3 N, (if P a then 1 else 0) + (if P (rot a) then 1 else 0) +
      (if P (rot (rot a)) then 1 else 0) = (1 : ℕ))
    (g : ℤ × ℤ × ℤ → ℕ) (hg : ∀ a, g (rot a) = g a) :
    ∑ a ∈ vec3 N, g a = 3 * ∑ a ∈ (vec3 N).filter P, g a := by
  have h1 : ∑ a ∈ vec3 N, g a = ∑ a ∈ vec3 N, ((if P a then g a else 0) +
      (if P (rot a) then g (rot a) else 0) +
      (if P (rot (rot a)) then g (rot (rot a)) else 0)) := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have h := hP a ha
    rw [hg (rot a), hg a]
    by_cases p1 : P a <;> by_cases p2 : P (rot a) <;> by_cases p3 : P (rot (rot a)) <;>
      simp [p1, p2, p3] at h ⊢
  have h2 : ∑ a ∈ vec3 N, (if P (rot a) then g (rot a) else 0) =
      ∑ a ∈ vec3 N, (if P a then g a else 0) :=
    Finset.sum_equiv rot (fun a ↦ rot_mem_vec3 a) fun _ _ ↦ rfl
  have h3 : ∑ a ∈ vec3 N, (if P (rot (rot a)) then g (rot (rot a)) else 0) =
      ∑ a ∈ vec3 N, (if P a then g a else 0) :=
    Finset.sum_equiv (rot.trans rot)
      (fun a ↦ (rot_mem_vec3 a).trans (rot_mem_vec3 (rot a))) fun _ _ ↦ rfl
  rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, h2, h3, Finset.sum_filter]
  ring

/-- The count of (H) over the vectors satisfying `P`, for a predicate selecting one vector in
each rotation orbit: a factor `9`. -/
theorem hurwitzCount_eq_nine {N : ℕ} (P : ℤ × ℤ × ℤ → Prop) [DecidablePred P]
    (hP : ∀ a ∈ vec3 N, (if P a then 1 else 0) + (if P (rot a) then 1 else 0) +
      (if P (rot (rot a)) then 1 else 0) = (1 : ℕ)) (m : ℕ) :
    hurwitzCount N m =
      9 * ∑ a ∈ (vec3 N).filter P, ∑ c ∈ (vec3 N).filter P, pairCount m a c := by
  have h1 : hurwitzCount N m = ∑ a ∈ vec3 N, ∑ c ∈ vec3 N, pairCount m a c := rfl
  rw [h1, sum_vec3_rot P hP (fun a ↦ ∑ c ∈ vec3 N, pairCount m a c)
    (fun a ↦ Finset.sum_congr rfl fun c _ ↦ pairCount_rot_left m a c)]
  have h2 : ∀ a, ∑ c ∈ vec3 N, pairCount m a c = 3 * ∑ c ∈ (vec3 N).filter P, pairCount m a c :=
    fun a ↦ sum_vec3_rot P hP (fun c ↦ pairCount m a c) (fun c ↦ pairCount_rot_right m a c)
  simp only [h2, ← Finset.mul_sum]
  ring

/-- Sums of a function of a type: grouping by the value of the type. -/
theorem sum_comp_fiber {ι : Type*} (s : Finset ι) (τ : ι → ℤ) (T : Finset ℤ)
    (hτ : ∀ a ∈ s, τ a ∈ T) (f : ℤ → ℕ) :
    ∑ a ∈ s, f (τ a) = ∑ t ∈ T, (s.filter fun a ↦ τ a = t).card * f t := by
  calc ∑ a ∈ s, f (τ a) = ∑ a ∈ s, ∑ t ∈ T, if τ a = t then f t else 0 := by
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [Finset.sum_ite_eq T (τ a) f]
        simp [hτ a ha]
    _ = ∑ t ∈ T, ∑ a ∈ s, if τ a = t then f t else 0 := Finset.sum_comm
    _ = ∑ t ∈ T, (s.filter fun a ↦ τ a = t).card * f t := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]

end TauTrack.GrossZagier.TunnellClasses
