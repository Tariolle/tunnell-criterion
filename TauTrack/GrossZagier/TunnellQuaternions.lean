
import TauTrack.GrossZagier.Embeddings
import TauTrack.S73.HurwitzClassOne
import TauTrack.S54.Eta32Form
import TauTrack.Siegel.TunnellSeries
import TauTrack.Siegel.EvenQuatGram
import TauTrack.Siegel.LatticeCholesky
import TauCeti.NumberTheory.ModularForms.ThetaSeries.GeneralLevel
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Independence
import TauCeti.NumberTheory.ModularForms.SturmBound
import TauCeti.NumberTheory.ModularForms.TrivialNebentypus


/-!
Inside Hamilton's quaternion algebra `B₂ = ℍ[ℚ, −1, 0, −1]` and the Hurwitz maximal order
`𝒪_H = ℤ⟨1, i, j, ζ⟩` (`ζ = (1 + i + j + k)/2`), let `ω = (−1 + i + j + k)/2` (`ω² + ω + 1 = 0`).

* **Section 1 (The 2-class Pizer order `R₁`, conjugate `R₂`, and connecting ideal `I₁₂`)**:
  - `R1 = ℤ⟨1, ω, 4i, 4j⟩ = ℤ[ω] + 4𝒪_H ⊂ 𝒪_H`, of index 16, reduced discriminant 32, and unit
    group `R₁ˣ = {±1, ±ω, ±ω²}` of cardinality `6` (`w₁ = 3`).
  - With `g = 1 + 2k ∈ 𝒪_H` (`nrd g = 5 ≡ 1 (mod 4)`), the order
    `R2 = {q ∈ 𝒪_H | star g * q * g ∈ R1} = ℤ⟨1, ω − 2i − 2j, 4i, 4j⟩` has index 16 and unit
    group `R₂ˣ = {±1}` of cardinality `2` (`w₂ = 1`).
  - The connecting left-`R₂`, right-`R₁` ideal `I12 = g · R₁ + 4𝒪_H = {q ∈ 𝒪_H | star g * q ∈ R₁}`
    is non-principal (`I12_not_principal`). Every odd-norm ideal `x · R₁ + 4𝒪_H` (`x ∈ 𝒪_H`) lies
    in the class of `R₁` or `I₁₂` (`rightIdealOf_two_classes`), matching the mass
    `1/#R₁ˣ + 1/#R₂ˣ = 1/6 + 1/2 = 2/3` (`mass_R1_R2`).

* **Section 2 (Brandt theta series and level-32 basis problem)**:
  - `gramR1`, `gramR2`, `gramI12 : Gram32` realize `2·nrd` on `R₁`, `R₂`, `I₁₂` as positive
    definite even quaternary lattices of determinant `32² = 1024` and level dividing `32`, giving
    theta forms `θ₁, θ₂, θ₁₂ ∈ M₂(Γ₀(32))`.
  - Using the Sturm bound on `M₂(Γ₀(32))` (`[SL₂(ℤ) : Γ₀(32)] = 48`, checking `q⁰..q⁸`):
    1. `theta_relation32`: **`3·θ₂ = θ₁ + 2·θ₁₂`**.
    2. `form32_eq`: **`(θ₁ − θ₁₂)/6 = η(4z)²η(8z)²`** (`eta32FormGamma0`).
    3. `eis32_eq`: **`θ₁/6 + θ₁₂/2`** equals an explicit linear combination of `correctedE2` at
       levels `2, 4, 8, 16, 32`.
  - `grossTheta32_eq`: Gross's height-pairing form splits as
    `½(c₁²θ₁ + 2c₁c₂θ₁₂ + c₂²θ₂) = (3/4)(c₁ + c₂)²·E₃₂ + ((3c₁ − c₂)²/4)·f₃₂`.

* **Section 3 (Exact `ℤ³` bijection for every `n ≡ 3 (mod 8)`)**:
  - `e1 n` and `e2 n` count embeddings of `O_{-n}` into `R₁` and `R₂`: by Gross's ternary forms,
    `e1 n = #{x² + y² + z² = n : x ≡ y ≡ z (mod 8)}` and
    `e2 n = #{x² + y² + z² = n : x ≡ y ≡ z + 4 (mod 8)}`.
  - Via `(X, Y, Z) ↦ (Y + 2Z, Y − 2Z, X)`, `#{X² + 2Y² + 32w² = n} = 2(e₁ + e₂)` and
    `#{X² + 2Y² + 8Z² = n} = 2e₁ + 6e₂`.
  - `coeff_tunnellSeries_one_eq_emb_sub`: **`coeff n (tunnellSeries 1) = e1 n − e2 n`** for every
    `n ≡ 3 (mod 8)`.
  - `grossTheta32_tunnell`: the `eta32FormGamma0`-component of Gross's height-pairing form at the
    Gross point `c_{-n}` has coefficient **`u² · (coeff n (tunnellSeries 1))² / 16`**.
-/

open Quaternion Module ModularForm UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup
  TauCeti PowerSeries
open scoped MatrixGroups ArithmeticFunction.sigma Matrix

namespace TauTrack.GrossZagier.TunnellQuaternions

open TauTrack.GrossZagier TauTrack.S52 TauTrack.S54 TauTrack.S73.HurwitzEmbeddings
  TauTrack.S73.HurwitzClassOne TauTrack.Siegel.Tunnell TauCeti.IntegralLattice
  TauCeti.ModularForm TauCeti.EisensteinSeries TauTrack.Siegel TauTrack.Siegel.LatticeCholesky

/-! ## Section 1: The 2-class Pizer order `R₁`, conjugate `R₂`, and ideal `I₁₂` -/

/-- Hamilton's rational quaternion algebra `B_{2,∞} = (−1, −1)` over `ℚ`. -/
abbrev B2 := ℍ[ℚ, -1, 0, -1]

/-- The primitive cube root of unity `ω = (−1 + i + j + k)/2 ∈ 𝒪_H`. -/
def omega : B2 := ⟨-1 / 2, 1 / 2, 1 / 2, 1 / 2⟩

theorem omega_mem_hurwitz : omega ∈ hurwitz := by
  refine ⟨![-1, 0, 0, 1], ?_⟩
  rw [ofCoord_hurB]
  ext <;> simp [omega]
  norm_num

/-- The conjugator `g = 1 + 2k ∈ 𝒪_H`, of reduced norm `5 ≡ 1 (mod 4)`. -/
def gConj : B2 := ⟨1, 0, 0, 2⟩

theorem star_gConj_mem_hurwitz : star gConj ∈ hurwitz := by
  have : star gConj = ⟨1, 0, 0, -2⟩ := by ext <;> simp [gConj]
  rw [this]
  exact mem_hurwitz_of_int 1 0 0 (-2)

theorem gConj_mul_star : gConj * star gConj = ⟨5, 0, 0, 0⟩ := by
  ext <;> simp [gConj]
  norm_num

private theorem zsmul_B2 (n : ℤ) (q : B2) : n • q = (n : ℚ) • q :=
  (Int.cast_smul_eq_zsmul ℚ n q).symm

private theorem mk_rat_mul_eq_zsmul (n : ℤ) (q : B2) :
    (⟨(n : ℚ), 0, 0, 0⟩ : B2) * q = n • q := by
  rw [zsmul_B2]
  ext <;> simp

/-! ### The order `R₁ = ℤ⟨1, ω, 4i, 4j⟩ = ℤ[ω] + 4𝒪_H` -/

/-- The `ℤ`-basis `1, ω, 4i, 4j` of the Pizer order `R₁`. -/
def basisR1 : Fin 4 → B2 :=
  ![⟨1, 0, 0, 0⟩, omega, ⟨0, 4, 0, 0⟩, ⟨0, 0, 4, 0⟩]

theorem ofCoord_R1 (x : Fin 4 → ℤ) :
    ofCoord basisR1 x = ⟨x 0 - x 1 / 2, x 1 / 2 + 4 * x 2, x 1 / 2 + 4 * x 3, x 1 / 2⟩ := by
  ext <;> simp [ofCoord, Fin.sum_univ_four, basisR1, omega] <;> ring

private theorem ofCoord_hurB_injective : Function.Injective (ofCoord hurB) := by
  intro x y h
  have h0 := congrArg QuaternionAlgebra.re h
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  have h3 := congrArg QuaternionAlgebra.imK h
  simp only [ofCoord_hurB] at h0 h1 h2 h3
  have e3 : x 3 = y 3 := by exact_mod_cast (by linarith : (x 3 : ℚ) = y 3)
  have e0 : x 0 = y 0 := by
    have : (x 0 : ℚ) = y 0 := by rw [e3] at h0; linarith
    exact_mod_cast this
  have e1 : x 1 = y 1 := by
    have : (x 1 : ℚ) = y 1 := by rw [e3] at h1; linarith
    exact_mod_cast this
  have e2 : x 2 = y 2 := by
    have : (x 2 : ℚ) = y 2 := by rw [e3] at h2; linarith
    exact_mod_cast this
  funext i
  fin_cases i <;> assumption

private def mulR1 (x y : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![x 0 * y 0 - x 1 * y 1 - 4 * x 1 * y 2 - 16 * x 2 * y 2 + 16 * x 2 * y 3 - 4 * x 3 * y 1 -
      16 * x 3 * y 2 - 16 * x 3 * y 3,
    x 0 * y 1 + x 1 * y 0 - x 1 * y 1 - 4 * x 1 * y 2 + 4 * x 1 * y 3 + 4 * x 2 * y 1 +
      32 * x 2 * y 3 - 4 * x 3 * y 1 - 32 * x 3 * y 2,
    x 0 * y 2 - x 1 * y 3 + x 2 * y 0 - x 2 * y 1 - 4 * x 2 * y 3 + x 3 * y 1 + 4 * x 3 * y 2,
    x 0 * y 3 + x 1 * y 2 - x 1 * y 3 - x 2 * y 1 - 4 * x 2 * y 3 + x 3 * y 0 + 4 * x 3 * y 2]

private theorem ofCoord_mul_R1 (x y : Fin 4 → ℤ) :
    ofCoord basisR1 x * ofCoord basisR1 y = ofCoord basisR1 (mulR1 x y) := by
  rw [ofCoord_R1, ofCoord_R1, ofCoord_R1]
  ext <;> simp [mulR1] <;> ring

/-- **The Pizer order `R₁ = ℤ⟨1, ω, 4i, 4j⟩` of reduced discriminant `32`.** -/
def R1 : Subalgebra ℤ B2 where
  carrier := Set.range (ofCoord basisR1)
  mul_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨mulR1 x y, (ofCoord_mul_R1 x y).symm⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, ofCoord_add basisR1 x y⟩
  algebraMap_mem' n := ⟨![n, 0, 0, 0], by rw [ofCoord_R1]; ext <;> simp⟩

theorem R1_le_hurwitz : R1 ≤ hurwitz := by
  rintro _ ⟨x, rfl⟩
  refine ⟨![x 0 - x 1, 4 * x 2, 4 * x 3, x 1], ?_⟩
  rw [ofCoord_hurB, ofCoord_R1]
  ext <;> simp <;> ring

theorem mem_R1_ofCoord_hurB (y : Fin 4 → ℤ) :
    ofCoord hurB y ∈ R1 ↔ 4 ∣ y 1 ∧ 4 ∣ y 2 := by
  constructor
  · rintro ⟨x, hx⟩
    have h : ofCoord hurB ![x 0 - x 1, 4 * x 2, 4 * x 3, x 1] = ofCoord hurB y := by
      rw [← hx, ofCoord_hurB, ofCoord_R1]
      ext <;> simp <;> ring
    have heq := ofCoord_hurB_injective h
    exact ⟨⟨x 2, (congrFun heq 1).symm⟩, ⟨x 3, (congrFun heq 2).symm⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨![y 0 + y 3, y 3, a, b], ?_⟩
    rw [ofCoord_R1, ofCoord_hurB]
    have ha' : (y 1 : ℚ) = 4 * a := by exact_mod_cast ha
    have hb' : (y 2 : ℚ) = 4 * b := by exact_mod_cast hb
    ext <;> simp [ha', hb'] <;> ring

theorem four_smul_mem_R1 {h : B2} (hh : h ∈ hurwitz) : (4 : ℤ) • h ∈ R1 := by
  obtain ⟨y, rfl⟩ := hh
  have heq : (4 : ℤ) • ofCoord hurB y = ofCoord hurB (fun i ↦ 4 * y i) := by
    rw [zsmul_B2, ofCoord_hurB, ofCoord_hurB]
    ext <;> simp <;> ring
  rw [heq, mem_R1_ofCoord_hurB]
  exact ⟨dvd_mul_right 4 _, dvd_mul_right 4 _⟩

private theorem star_mem_R1 {q : B2} (hq : q ∈ R1) : star q ∈ R1 := by
  obtain ⟨x, rfl⟩ := hq
  refine ⟨![x 0 - x 1, -x 1, -x 2, -x 3], ?_⟩
  rw [ofCoord_R1, ofCoord_R1]
  ext <;> simp <;> ring

/-! ### The conjugate order `R₂ = ℤ⟨1, ω − 2i − 2j, 4i, 4j⟩` -/

/-- The `ℤ`-basis `1, ω − 2i − 2j, 4i, 4j` of the second Pizer order `R₂`. -/
def basisR2 : Fin 4 → B2 :=
  ![⟨1, 0, 0, 0⟩, ⟨-1 / 2, -3 / 2, -3 / 2, 1 / 2⟩, ⟨0, 4, 0, 0⟩, ⟨0, 0, 4, 0⟩]

theorem ofCoord_R2 (x : Fin 4 → ℤ) :
    ofCoord basisR2 x =
      ⟨x 0 - x 1 / 2, -(3 * x 1 / 2) + 4 * x 2, -(3 * x 1 / 2) + 4 * x 3, x 1 / 2⟩ := by
  ext <;> simp [ofCoord, Fin.sum_univ_four, basisR2] <;> ring

private def mulR2 (x y : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![x 0 * y 0 - 5 * x 1 * y 1 + 12 * x 1 * y 2 - 16 * x 2 * y 2 + 16 * x 2 * y 3 +
      12 * x 3 * y 1 - 16 * x 3 * y 2 - 16 * x 3 * y 3,
    x 0 * y 1 + x 1 * y 0 - x 1 * y 1 + 12 * x 1 * y 2 - 12 * x 1 * y 3 - 12 * x 2 * y 1 +
      32 * x 2 * y 3 + 12 * x 3 * y 1 - 32 * x 3 * y 2,
    x 0 * y 2 + 4 * x 1 * y 2 - 5 * x 1 * y 3 + x 2 * y 0 - 5 * x 2 * y 1 + 12 * x 2 * y 3 +
      5 * x 3 * y 1 - 12 * x 3 * y 2,
    x 0 * y 3 + 5 * x 1 * y 2 - 5 * x 1 * y 3 - 5 * x 2 * y 1 + 12 * x 2 * y 3 + x 3 * y 0 +
      4 * x 3 * y 1 - 12 * x 3 * y 2]

private theorem ofCoord_mul_R2 (x y : Fin 4 → ℤ) :
    ofCoord basisR2 x * ofCoord basisR2 y = ofCoord basisR2 (mulR2 x y) := by
  rw [ofCoord_R2, ofCoord_R2, ofCoord_R2]
  ext <;> simp [mulR2] <;> ring

/-- **The second Pizer order `R₂ = ℤ⟨1, ω − 2i − 2j, 4i, 4j⟩` of reduced discriminant `32`.** -/
def R2 : Subalgebra ℤ B2 where
  carrier := Set.range (ofCoord basisR2)
  mul_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨mulR2 x y, (ofCoord_mul_R2 x y).symm⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, ofCoord_add basisR2 x y⟩
  algebraMap_mem' n := ⟨![n, 0, 0, 0], by rw [ofCoord_R2]; ext <;> simp⟩

theorem R2_le_hurwitz : R2 ≤ hurwitz := by
  rintro _ ⟨x, rfl⟩
  refine ⟨![x 0 - x 1, 4 * x 2 - 2 * x 1, 4 * x 3 - 2 * x 1, x 1], ?_⟩
  rw [ofCoord_hurB, ofCoord_R2]
  ext <;> simp <;> ring

theorem mem_R2_ofCoord_hurB (y : Fin 4 → ℤ) :
    ofCoord hurB y ∈ R2 ↔ 4 ∣ (y 1 + 2 * y 3) ∧ 4 ∣ (y 2 + 2 * y 3) := by
  constructor
  · rintro ⟨x, hx⟩
    have h : ofCoord hurB ![x 0 - x 1, 4 * x 2 - 2 * x 1, 4 * x 3 - 2 * x 1, x 1] =
        ofCoord hurB y := by
      rw [← hx, ofCoord_hurB, ofCoord_R2]
      ext <;> simp <;> ring
    have heq := ofCoord_hurB_injective h
    have h1 := congrFun heq 1
    have h2 := congrFun heq 2
    have h3 := congrFun heq 3
    simp at h1 h2 h3
    exact ⟨⟨x 2, by omega⟩, ⟨x 3, by omega⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨![y 0 + y 3, y 3, a, b], ?_⟩
    rw [ofCoord_R2, ofCoord_hurB]
    have ha' : (y 1 : ℚ) = 4 * a - 2 * y 3 := by exact_mod_cast (by omega : y 1 = 4 * a - 2 * y 3)
    have hb' : (y 2 : ℚ) = 4 * b - 2 * y 3 := by exact_mod_cast (by omega : y 2 = 4 * b - 2 * y 3)
    ext <;> simp [ha', hb'] <;> ring

/-- **`R₂` is the local conjugate of `R₁` by `g = 1 + 2k` inside `𝒪_H`**:
`q ∈ R₂ ↔ q ∈ 𝒪_H ∧ star g * q * g ∈ R₁`. -/
theorem mem_R2_iff_conj_mem_R1 {q : B2} :
    q ∈ R2 ↔ q ∈ hurwitz ∧ star gConj * q * gConj ∈ R1 := by
  constructor
  · intro hq
    refine ⟨R2_le_hurwitz hq, ?_⟩
    obtain ⟨x, rfl⟩ := hq
    refine ⟨![5 * x 0, 5 * x 1, -x 1 - 3 * x 2 + 4 * x 3, 2 * x 1 - 4 * x 2 - 3 * x 3], ?_⟩
    rw [ofCoord_R1, ofCoord_R2]
    ext <;> simp [gConj] <;> ring
  · rintro ⟨⟨y, rfl⟩, hconj⟩
    have hcalc : star gConj * ofCoord hurB y * gConj =
        ofCoord hurB ![5 * y 0, -3 * y 1 + 4 * y 2 - 2 * y 3,
          -4 * y 1 - 3 * y 2 - 6 * y 3, 5 * y 3] := by
      rw [ofCoord_hurB, ofCoord_hurB]
      ext <;> simp [gConj] <;> ring
    rw [hcalc, mem_R1_ofCoord_hurB] at hconj
    rw [mem_R2_ofCoord_hurB]
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hconj
    simp at ha hb
    exact ⟨⟨y 1 - y 2 + y 3 + a, by omega⟩, ⟨y 1 + y 2 + 2 * y 3 + b, by omega⟩⟩

/-! ### The connecting left-`R₂`, right-`R₁` ideal `I₁₂` and class number 2 -/

/-- A reduced `ℤ`-basis of the connecting ideal `I₁₂ = g·R₁ + 4𝒪_H`. -/
def basisI12 : Fin 4 → B2 :=
  ![⟨1 / 2, -3 / 2, 1 / 2, 1 / 2⟩, ⟨1 / 2, -1 / 2, 3 / 2, -1 / 2⟩,
    ⟨-1, -1, -1, -1⟩, ⟨-1, 1, 1, 1⟩]

theorem ofCoord_I12 (x : Fin 4 → ℤ) :
    ofCoord basisI12 x =
      ⟨x 0 / 2 + x 1 / 2 - x 2 - x 3, -(3 * x 0 / 2) - x 1 / 2 - x 2 + x 3,
       x 0 / 2 + 3 * x 1 / 2 - x 2 + x 3, x 0 / 2 - x 1 / 2 - x 2 + x 3⟩ := by
  ext <;> simp [ofCoord, Fin.sum_univ_four, basisI12] <;> ring

/-- **The connecting ideal `I₁₂ = g·R₁ + 4𝒪_H`**, as an additive subgroup of `B₂`. -/
def I12 : AddSubgroup B2 where
  carrier := Set.range (ofCoord basisI12)
  add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, ofCoord_add basisI12 x y⟩
  zero_mem' := ⟨0, ofCoord_zero basisI12⟩
  neg_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨-x, ofCoord_neg basisI12 x⟩

theorem I12_le_hurwitz : I12 ≤ hurwitz.toSubring.toAddSubgroup := by
  rintro _ ⟨x, rfl⟩
  refine ⟨![x 1 - 2 * x 3, -2 * x 0, 2 * x 1, x 0 - x 1 - 2 * x 2 + 2 * x 3], ?_⟩
  rw [ofCoord_hurB, ofCoord_I12]
  ext <;> simp <;> ring

/-- **`I₁₂ = {q ∈ 𝒪_H | star g * q ∈ R₁}`.** -/
theorem mem_I12_iff_star_mul_mem_R1 {q : B2} :
    q ∈ I12 ↔ q ∈ hurwitz ∧ star gConj * q ∈ R1 := by
  constructor
  · intro hq
    refine ⟨I12_le_hurwitz hq, ?_⟩
    obtain ⟨x, rfl⟩ := hq
    refine ⟨![x 0 - 2 * x 1 - 2 * x 2 + 4 * x 3, -x 0 - 3 * x 1 + 2 * x 2 + 6 * x 3,
      x 1 - x 2, x 0 + x 1 - x 3], ?_⟩
    rw [ofCoord_R1, ofCoord_I12]
    ext <;> simp [gConj] <;> ring
  · rintro ⟨⟨y, rfl⟩, hmul⟩
    have hcalc : star gConj * ofCoord hurB y =
        ofCoord hurB ![3 * y 0 + 2 * y 3, 2 * y 0 + y 1 + 2 * y 2 + 2 * y 3,
          2 * y 0 - 2 * y 1 + y 2, -4 * y 0 - y 3] := by
      rw [ofCoord_hurB, ofCoord_hurB]
      ext <;> simp [gConj] <;> ring
    rw [hcalc, mem_R1_ofCoord_hurB] at hmul
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hmul
    simp at ha hb
    set u : ℤ := 2 * a - y 0 - y 2 - y 3
    set v : ℤ := 2 * b - y 0 + y 1
    have hy1 : y 1 = 2 * u := by omega
    have hy2 : y 2 = 2 * v := by omega
    have h4a : 4 * (v - a) = -2 * y 0 - y 1 - 2 * y 3 := by omega
    have h4b : 4 * (b + u - y 0) = -2 * y 0 + y 2 := by omega
    refine ⟨![-u, v, v - a, b + u - y 0], ?_⟩
    rw [ofCoord_I12, ofCoord_hurB]
    have hy1' : (y 1 : ℚ) = 2 * u := by exact_mod_cast hy1
    have hy2' : (y 2 : ℚ) = 2 * v := by exact_mod_cast hy2
    have h4a' : (4 : ℚ) * (v - a) = -2 * y 0 - y 1 - 2 * y 3 := by exact_mod_cast h4a
    have h4b' : (4 : ℚ) * (b + u - y 0) = -2 * y 0 + y 2 := by exact_mod_cast h4b
    ext <;> simp <;> linarith

/-- `I₁₂` is a left `R₂`-module (`R₂ · I₁₂ ⊆ I₁₂`). -/
theorem R2_mul_I12_mem {a b : B2} (ha : a ∈ R2) (hb : b ∈ I12) : a * b ∈ I12 := by
  rw [mem_I12_iff_star_mul_mem_R1] at hb ⊢
  rw [mem_R2_iff_conj_mem_R1] at ha
  refine ⟨hurwitz.mul_mem ha.1 hb.1, ?_⟩
  have h5 : (star gConj * a * gConj) * (star gConj * b) = (5 : ℤ) • (star gConj * (a * b)) := by
    calc (star gConj * a * gConj) * (star gConj * b)
        = star gConj * a * (gConj * star gConj) * b := by noncomm_ring
      _ = star gConj * a * ⟨5, 0, 0, 0⟩ * b := by rw [gConj_mul_star]
      _ = ⟨(5 : ℤ), 0, 0, 0⟩ * (star gConj * (a * b)) := by
          ext <;> simp <;> ring
      _ = (5 : ℤ) • (star gConj * (a * b)) := mk_rat_mul_eq_zsmul 5 _
  have hsub : star gConj * (a * b) =
      (star gConj * a * gConj) * (star gConj * b) - (4 : ℤ) • (star gConj * a * b) := by
    rw [h5, mul_assoc]
    abel
  rw [hsub]
  exact R1.sub_mem (R1.mul_mem ha.2 hb.2)
    (four_smul_mem_R1 (hurwitz.mul_mem (hurwitz.mul_mem star_gConj_mem_hurwitz ha.1) hb.1))

/-- `I₁₂` is a right `R₁`-module (`I₁₂ · R₁ ⊆ I₁₂`). -/
theorem I12_mul_R1_mem {a b : B2} (ha : a ∈ I12) (hb : b ∈ R1) : a * b ∈ I12 := by
  rw [mem_I12_iff_star_mul_mem_R1] at ha ⊢
  exact ⟨hurwitz.mul_mem ha.1 (R1_le_hurwitz hb), by rw [← mul_assoc]; exact R1.mul_mem ha.2 hb⟩

/-- The right `R₁`-ideal `x · R₁ + 4𝒪_H` generated locally at `2` by `x ∈ 𝒪_H`. -/
def rightIdealOf (x : B2) : Set B2 :=
  {q | ∃ r ∈ R1, ∃ h ∈ hurwitz, q = x * r + (4 : ℤ) • h}

private def hurMulZMod4 (x y : Fin 4 → ZMod 4) : Fin 4 → ZMod 4 :=
  ![x 0 * y 0 - x 1 * y 1 - x 1 * y 2 - x 1 * y 3 + x 2 * y 1 - x 2 * y 2 - x 3 * y 2 -
      x 3 * y 3,
    x 0 * y 1 + x 1 * y 0 - x 1 * y 2 + x 2 * y 1 + x 2 * y 3 + x 3 * y 1 - x 3 * y 2,
    x 0 * y 2 - x 1 * y 2 - x 1 * y 3 + x 2 * y 0 + x 2 * y 1 + x 2 * y 3 + x 3 * y 1,
    x 0 * y 3 + 2 * x 1 * y 2 + x 1 * y 3 - 2 * x 2 * y 1 - x 2 * y 3 + x 3 * y 0 - x 3 * y 1 +
      x 3 * y 2 + x 3 * y 3]

private def hurNrdMod2 (x : Fin 4 → ZMod 4) : ZMod 4 :=
  x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 * (x 0 + x 1 + x 2) + x 3 ^ 2

private def hurConjCoord (c : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![c 0 + c 3, -c 1, -c 2, -c 3]

private theorem star_ofCoord_hurB (c : Fin 4 → ℤ) :
    star (ofCoord hurB c) = ofCoord hurB (hurConjCoord c) := by
  rw [ofCoord_hurB, ofCoord_hurB]
  ext <;> simp [hurConjCoord] <;> ring

private def u4Hur : List (Fin 4 → ℤ) :=
  [![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![-1, -1, -1, 2]]

private def u12Hur : List (Fin 4 → ℤ) :=
  [![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![1, 1, 1, -2],
   ![0, 0, 0, -1], ![-1, -1, -1, 1], ![0, 0, 1, -1], ![-1, -1, 0, 1],
   ![0, 1, 0, -1], ![-1, 0, -1, 1], ![0, 1, 1, -1], ![-1, 0, 0, 1]]

private def starGHur : Fin 4 → ℤ := ![3, 2, 2, -4]

private theorem ofCoord_hurB_starGHur : ofCoord hurB starGHur = star gConj := by
  rw [ofCoord_hurB]
  ext <;> simp [starGHur, gConj] <;> norm_num

private theorem u4Hur_nrd_one : ∀ u ∈ u4Hur, nrd (ofCoord hurB u) = 1 := by
  intro u hu
  simp only [u4Hur, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl <;> (rw [ofCoord_hurB]; norm_num [nrd])

private theorem u12Hur_nrd_one : ∀ u ∈ u12Hur, nrd (ofCoord hurB u) = 1 := by
  intro u hu
  simp only [u12Hur, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rw [ofCoord_hurB]; norm_num [nrd])

private theorem mod4_double_coset_cover :
    ∀ x : Fin 4 → ZMod 4, (hurNrdMod2 x = 1 ∨ hurNrdMod2 x = 3) →
      (∃ u ∈ u4Hur,
        let p := hurMulZMod4 (fun i ↦ (hurConjCoord u i : ZMod 4)) x
        p 1 = 0 ∧ p 2 = 0) ∨
      (∃ u ∈ u12Hur,
        let p := hurMulZMod4 (fun i ↦ (starGHur i : ZMod 4))
          (hurMulZMod4 (fun i ↦ (hurConjCoord u i : ZMod 4)) x)
        p 1 = 0 ∧ p 2 = 0) := by
  decide +kernel

private theorem hurMul_mod4_eq (x y : Fin 4 → ℤ) (i : Fin 4) :
    (hurMul x y i : ZMod 4) =
      hurMulZMod4 (fun j ↦ (x j : ZMod 4)) (fun j ↦ (y j : ZMod 4)) i := by
  fin_cases i <;> simp [hurMul, hurMulZMod4]

private theorem rightIdealOf_eq_mul_R1 {x u : B2} (hu : u ∈ hurwitz)
    (hun : nrd u = 1) (hodd : ∃ m : ℤ, nrd x = 2 * m + 1) (hr0 : star u * x ∈ R1) :
    rightIdealOf x = (fun r ↦ u * r) '' (R1 : Set B2) := by
  have hus : u * star u = 1 := by rw [mul_star_eq_nrd, hun]; simp
  have hsu : star u * u = 1 := by
    have : star u * u = u * star u := by ext <;> simp <;> ring
    rw [this, hus]
  have hsu_hur : star u ∈ hurwitz := by
    obtain ⟨c, rfl⟩ := hu
    rw [star_ofCoord_hurB]
    exact ⟨_, rfl⟩
  ext q
  constructor
  · rintro ⟨r, hr, h, hh, rfl⟩
    refine ⟨(star u * x) * r + (4 : ℤ) • (star u * h),
      R1.add_mem (R1.mul_mem hr0 hr) (four_smul_mem_R1 (hurwitz.mul_mem hsu_hur hh)), ?_⟩
    dsimp only
    rw [mul_add, mul_smul_comm, ← mul_assoc, ← mul_assoc, hus, one_mul, ← mul_assoc, hus, one_mul]
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨m, hm⟩ := hodd
    set r0 : B2 := star u * x
    have hnr0 : x * star r0 = (2 * m + 1 : ℤ) • u := by
      have hst : star r0 = star x * u := by
        simp only [r0, star_mul, star_star]
      rw [hst, ← mul_assoc, mul_star_eq_nrd, hm]
      change (⟨2 * (m : ℚ) + 1, 0, 0, 0⟩ : B2) * u = _
      rw [← mk_rat_mul_eq_zsmul]
      congr 1
      ext <;> simp
    have hsr0 : star r0 ∈ R1 := star_mem_R1 hr0
    set t : ℤ := m * m + m
    refine ⟨(2 * m + 1 : ℤ) • (star r0 * r), R1.smul_mem (R1.mul_mem hsr0 hr) _,
      (-t) • (u * r), hurwitz.smul_mem (hurwitz.mul_mem hu (R1_le_hurwitz hr)) _, ?_⟩
    dsimp only
    rw [mul_smul_comm, ← mul_assoc, hnr0, smul_mul_assoc, smul_smul, smul_smul, ← add_smul]
    have h1 : (2 * m + 1) * (2 * m + 1) + 4 * (-t) = 1 := by simp only [t]; ring
    rw [h1, one_zsmul]

private theorem rightIdealOf_eq_mul_I12 {x u : B2} (hx : x ∈ hurwitz) (hu : u ∈ hurwitz)
    (hun : nrd u = 1) (hodd : ∃ m : ℤ, nrd x = 2 * m + 1)
    (hr1 : star gConj * (star u * x) ∈ R1) :
    rightIdealOf x = (fun y ↦ u * y) '' (I12 : Set B2) := by
  have hus : u * star u = 1 := by rw [mul_star_eq_nrd, hun]; simp
  have hsu_hur : star u ∈ hurwitz := by
    obtain ⟨c, rfl⟩ := hu
    rw [star_ofCoord_hurB]
    exact ⟨_, rfl⟩
  ext q
  constructor
  · rintro ⟨r, hr, h, hh, rfl⟩
    have hyI : star u * (x * r + (4 : ℤ) • h) ∈ I12 := by
      rw [mem_I12_iff_star_mul_mem_R1]
      refine ⟨hurwitz.mul_mem hsu_hur (hurwitz.add_mem (hurwitz.mul_mem hx (R1_le_hurwitz hr))
        (hurwitz.smul_mem hh 4)), ?_⟩
      have heq : star gConj * (star u * (x * r + (4 : ℤ) • h)) =
          (star gConj * (star u * x)) * r + (4 : ℤ) • (star gConj * (star u * h)) := by
        rw [mul_add, mul_add, mul_smul_comm, mul_smul_comm, ← mul_assoc (star u),
          ← mul_assoc (star gConj)]
      rw [heq]
      exact R1.add_mem (R1.mul_mem hr1 hr)
        (four_smul_mem_R1 (hurwitz.mul_mem star_gConj_mem_hurwitz (hurwitz.mul_mem hsu_hur hh)))
    refine ⟨star u * (x * r + (4 : ℤ) • h), hyI, ?_⟩
    dsimp only
    rw [← mul_assoc, hus, one_mul]
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨m, hm⟩ := hodd
    have hy_hur : y ∈ hurwitz := I12_le_hurwitz hy
    have hgy_R1 : star gConj * y ∈ R1 := (mem_I12_iff_star_mul_mem_R1.mp hy).2
    set r1 : B2 := star gConj * (star u * x)
    have hsr1 : star r1 ∈ R1 := star_mem_R1 hr1
    have hprod : x * (star r1 * (star gConj * y)) = (5 * (2 * m + 1) : ℤ) • (u * y) := by
      have hst : star r1 = (star x * u) * gConj := by
        simp only [r1, star_mul, star_star, mul_assoc]
      have h5u : u * (⟨5, 0, 0, 0⟩ : B2) = ⟨5, 0, 0, 0⟩ * u := by ext <;> simp <;> ring
      calc x * (star r1 * (star gConj * y))
          = (x * star x) * (u * (gConj * star gConj)) * y := by rw [hst]; noncomm_ring
        _ = ⟨2 * (m : ℚ) + 1, 0, 0, 0⟩ * (u * ⟨5, 0, 0, 0⟩) * y := by
            rw [mul_star_eq_nrd, hm, gConj_mul_star]; rfl
        _ = ⟨((5 * (2 * m + 1) : ℤ) : ℚ), 0, 0, 0⟩ * (u * y) := by
            rw [h5u]
            ext <;> simp <;> ring
        _ = (5 * (2 * m + 1) : ℤ) • (u * y) := mk_rat_mul_eq_zsmul _ _
    set s : ℤ := 5 * m * m + 5 * m + 1
    refine ⟨(2 * m + 1 : ℤ) • (star r1 * (star gConj * y)),
      R1.smul_mem (R1.mul_mem hsr1 hgy_R1) _,
      (-s) • (u * y), hurwitz.smul_mem (hurwitz.mul_mem hu hy_hur) _, ?_⟩
    dsimp only
    rw [mul_smul_comm, hprod, smul_smul, smul_smul, ← add_smul]
    have h1 : (2 * m + 1) * (5 * (2 * m + 1)) + 4 * (-s) = 1 := by simp only [s]; ring
    rw [h1, one_zsmul]

/-- **Two-class theorem for `R₁`**: every odd-norm right `R₁`-ideal `x·R₁ + 4𝒪_H` (`x ∈ 𝒪_H`) is
isomorphic to either `R₁` or `I₁₂` via left multiplication by a Hurwitz unit. -/
theorem rightIdealOf_two_classes {x : B2} (hx : x ∈ hurwitz)
    (hodd : ∃ m : ℤ, nrd x = 2 * m + 1) :
    (∃ u ∈ hurwitz, nrd u = 1 ∧ rightIdealOf x = (fun r ↦ u * r) '' (R1 : Set B2)) ∨
    (∃ u ∈ hurwitz, nrd u = 1 ∧ rightIdealOf x = (fun y ↦ u * y) '' (I12 : Set B2)) := by
  obtain ⟨c, rfl⟩ := hx
  obtain ⟨m, hm⟩ := hodd
  have hq : hurQ c = 2 * (2 * m + 1) := by
    have h2 := two_nrd c
    rw [hm] at h2
    exact_mod_cast h2.symm
  have hmod : hurNrdMod2 (fun i ↦ (c i : ZMod 4)) = 1 ∨
      hurNrdMod2 (fun i ↦ (c i : ZMod 4)) = 3 := by
    have hn : c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 + c 3 * (c 0 + c 1 + c 2) + c 3 ^ 2 = 2 * m + 1 := by
      unfold hurQ at hq
      linarith
    have hcast : hurNrdMod2 (fun i ↦ (c i : ZMod 4)) = ((2 * m + 1 : ℤ) : ZMod 4) := by
      have := congrArg (Int.cast : ℤ → ZMod 4) hn
      simpa [hurNrdMod2] using this
    rw [hcast]
    rcases Int.emod_two_eq_zero_or_one m with hm2 | hm2
    · left
      obtain ⟨k, hk⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
      rw [hk]; push_cast
      have h4 : (4 : ZMod 4) = 0 := rfl
      linear_combination (k : ZMod 4) * h4
    · right
      obtain ⟨k, hk⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
      rw [hk]; push_cast
      have h4 : (4 : ZMod 4) = 0 := rfl
      linear_combination (k : ZMod 4) * h4
  rcases mod4_double_coset_cover (fun i ↦ (c i : ZMod 4)) hmod with ⟨u, hu, hp1, hp2⟩ |
      ⟨u, hu, hp1, hp2⟩
  · left
    refine ⟨ofCoord hurB u, ⟨u, rfl⟩, u4Hur_nrd_one u hu, ?_⟩
    refine rightIdealOf_eq_mul_R1 ⟨u, rfl⟩ (u4Hur_nrd_one u hu) ⟨m, hm⟩ ?_
    rw [star_ofCoord_hurB, ofCoord_hurB_mul, mem_R1_ofCoord_hurB]
    rw [← hurMul_mod4_eq] at hp1 hp2
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hp1,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hp2⟩
  · right
    refine ⟨ofCoord hurB u, ⟨u, rfl⟩, u12Hur_nrd_one u hu, ?_⟩
    refine rightIdealOf_eq_mul_I12 ⟨c, rfl⟩ ⟨u, rfl⟩ (u12Hur_nrd_one u hu) ⟨m, hm⟩ ?_
    rw [star_ofCoord_hurB, ofCoord_hurB_mul, ← ofCoord_hurB_starGHur, ofCoord_hurB_mul,
      mem_R1_ofCoord_hurB]
    have hmul2 : ∀ i : Fin 4, (hurMul starGHur (hurMul (hurConjCoord u) c) i : ZMod 4) =
        hurMulZMod4 (fun j ↦ (starGHur j : ZMod 4))
          (hurMulZMod4 (fun j ↦ (hurConjCoord u j : ZMod 4)) (fun j ↦ (c j : ZMod 4))) i := by
      intro i
      rw [hurMul_mod4_eq]
      congr 1
      ext j
      exact hurMul_mod4_eq (hurConjCoord u) c j
    have hp1' : (hurMul starGHur (hurMul (hurConjCoord u) c) 1 : ZMod 4) = 0 :=
      (hmul2 1).trans hp1
    have hp2' : (hurMul starGHur (hurMul (hurConjCoord u) c) 2 : ZMod 4) = 0 :=
      (hmul2 2).trans hp2
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hp1',
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hp2'⟩

/-! ## Section 2: Level-32 Brandt theta series and the basis problem -/

/-- An even positive definite quaternary form of determinant `32² = 1024` and level
dividing `32`. -/
abbrev Gram32 := TauTrack.Siegel.EvenQuatGram 32

/-! ### Reduced bases and Gram matrices of `R₁`, `R₂`, and `I₁₂` -/

/-- A reduced `ℤ`-basis of `R₁` (box size `441` for `m ≤ 8`). -/
def basisR1Red : Fin 4 → B2 :=
  ![⟨1, 0, 0, 0⟩, ⟨-1 / 2, 1 / 2, 1 / 2, 1 / 2⟩,
    ⟨1 / 2, 5 / 2, -3 / 2, -3 / 2⟩, ⟨1 / 2, -3 / 2, 5 / 2, -3 / 2⟩]

theorem ofCoord_R1Red (x : Fin 4 → ℤ) :
    ofCoord basisR1Red x =
      ⟨x 0 - x 1 / 2 + x 2 / 2 + x 3 / 2, x 1 / 2 + 5 * x 2 / 2 - 3 * x 3 / 2,
       x 1 / 2 - 3 * x 2 / 2 + 5 * x 3 / 2, x 1 / 2 - 3 * x 2 / 2 - 3 * x 3 / 2⟩ := by
  ext <;> simp [ofCoord, Fin.sum_univ_four, basisR1Red] <;> ring

theorem range_ofCoord_basisR1Red : Set.range (ofCoord basisR1Red) = (R1 : Set B2) := by
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨![x 0 - x 2 - x 3, x 1 - 3 * x 2 - 3 * x 3, x 2, x 3], ?_⟩
    rw [ofCoord_R1, ofCoord_R1Red]
    ext <;> simp <;> ring
  · rintro ⟨x, rfl⟩
    refine ⟨![x 0 + x 2 + x 3, x 1 + 3 * x 2 + 3 * x 3, x 2, x 3], ?_⟩
    rw [ofCoord_R1Red, ofCoord_R1]
    ext <;> simp <;> ring

/-- A reduced `ℤ`-basis of `R₂` (box size `189` for `m ≤ 8`). -/
def basisR2Red : Fin 4 → B2 :=
  ![⟨1, 0, 0, 0⟩, ⟨-1 / 2, -1 / 2, -1 / 2, 3 / 2⟩,
    ⟨-1 / 2, 5 / 2, -3 / 2, 1 / 2⟩, ⟨0, 1, 1, 1⟩]

theorem ofCoord_R2Red (x : Fin 4 → ℤ) :
    ofCoord basisR2Red x =
      ⟨x 0 - x 1 / 2 - x 2 / 2, -(x 1 / 2) + 5 * x 2 / 2 + x 3,
       -(x 1 / 2) - 3 * x 2 / 2 + x 3, 3 * x 1 / 2 + x 2 / 2 + x 3⟩ := by
  ext <;> simp [ofCoord, Fin.sum_univ_four, basisR2Red] <;> ring

theorem range_ofCoord_basisR2Red : Set.range (ofCoord basisR2Red) = (R2 : Set B2) := by
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨![x 0 + x 1 + x 3, 3 * x 1 + x 2 + 2 * x 3, x 1 + x 2 + x 3, x 1 + x 3], ?_⟩
    rw [ofCoord_R2, ofCoord_R2Red]
    ext <;> simp <;> ring
  · rintro ⟨x, rfl⟩
    refine ⟨![x 0 - x 3, x 1 - x 2 - x 3, x 2 - x 3, -x 1 + x 2 + 2 * x 3], ?_⟩
    rw [ofCoord_R2Red, ofCoord_R2]
    ext <;> simp <;> ring

/-- The Gram matrix of `2·nrd` on `R₁` in `basisR1Red`. -/
def gramR1 : Gram32 where
  G := !![2, -1, 1, 1; -1, 2, -1, -1; 1, -1, 22, -10; 1, -1, -10, 22]
  A := !![22, 10, -1, -1; 10, 22, 1, 1; -1, 1, 2, 1; -1, 1, 1, 2]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx (d0 := 2) (d1 := 3 / 2) (d2 := 64 / 3) (d3 := 16)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 2) (1 / 2) (1 / 2) (-1 / 3) (-1 / 3) (-1 / 2)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- The Gram matrix of `2·nrd` on `R₂` in `basisR2Red`. -/
def gramR2 : Gram32 where
  G := !![2, -1, -1, 0; -1, 6, 1, 1; -1, 1, 18, 3; 0, 1, 3, 6]
  A := !![18, 3, 1, -1; 3, 6, 0, -1; 1, 0, 2, -1; -1, -1, -1, 6]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx (d0 := 2) (d1 := 11 / 2) (d2 := 192 / 11)
      (d3 := 16 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 2) (-1 / 2) 0 (1 / 11) (2 / 11) (1 / 6)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- The Gram matrix of `2·nrd` on `I₁₂` in `basisI12`. -/
def gramI12 : Gram32 where
  G := !![6, 3, 0, -2; 3, 6, -2, 0; 0, -2, 8, -4; -2, 0, -4, 8]
  A := !![8, -4, 0, 2; -4, 8, 2, 0; 0, 2, 6, 3; 2, 0, 3, 6]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx (d0 := 6) (d1 := 9 / 2) (d2 := 64 / 9)
      (d3 := 16 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (1 / 2) 0 (-1 / 3) (-4 / 9) (2 / 9) (-1 / 2)) ?_
    simp [Fin.sum_univ_four]
    ring

theorem two_mul_nrd_R1Red (x : Fin 4 → ℤ) :
    2 * nrd (ofCoord basisR1Red x) = qf gramR1.G (x 0) (x 1) (x 2) (x 3) := by
  rw [ofCoord_R1Red]
  simp [nrd, qf, gramR1]
  ring

theorem two_mul_nrd_R2Red (x : Fin 4 → ℤ) :
    2 * nrd (ofCoord basisR2Red x) = qf gramR2.G (x 0) (x 1) (x 2) (x 3) := by
  rw [ofCoord_R2Red]
  simp [nrd, qf, gramR2]
  ring

theorem two_mul_nrd_I12 (x : Fin 4 → ℤ) :
    2 * nrd (ofCoord basisI12 x) = qf gramI12.G (x 0) (x 1) (x 2) (x 3) := by
  rw [ofCoord_I12]
  simp [nrd, qf, gramI12]
  ring

/-! ### Shell counts for `m ≤ 8` -/

private def shellsR1 : List ℕ := [1, 6, 0, 6, 6, 0, 0, 12, 0]
private def shellsR2 : List ℕ := [1, 2, 0, 6, 6, 8, 0, 12, 0]
private def shellsI12 : List ℕ := [1, 0, 0, 6, 6, 12, 0, 12, 0]

private theorem shellCount_gramR1 : ∀ m : ℕ, m < 9 →
    shellCount gramR1.G 3 3 1 1 (2 * (m : ℤ)) = shellsR1.getD m 0 := by decide +kernel

private theorem shellCount_gramR2 : ∀ m : ℕ, m < 9 →
    shellCount gramR2.G 3 1 1 1 (2 * (m : ℤ)) = shellsR2.getD m 0 := by decide +kernel

private theorem shellCount_gramI12 : ∀ m : ℕ, m < 9 →
    shellCount gramI12.G 2 2 1 1 (2 * (m : ℤ)) = shellsI12.getD m 0 := by decide +kernel

theorem shells_gramR1 (m : ℕ) (hm : m < 9) :
    gramR1.lattice.representationNumber (2 * m) = shellsR1.getD m 0 := by
  have h := gramR1.representationNumber_eq_shellCount (2 * m) 3 3 1 1
    (by simp [gramR1]; omega) (by simp [gramR1]; omega) (by simp [gramR1]; omega)
    (by simp [gramR1]; omega)
  push_cast at h
  rw [h, shellCount_gramR1 m hm]

theorem shells_gramR2 (m : ℕ) (hm : m < 9) :
    gramR2.lattice.representationNumber (2 * m) = shellsR2.getD m 0 := by
  have h := gramR2.representationNumber_eq_shellCount (2 * m) 3 1 1 1
    (by simp [gramR2]; omega) (by simp [gramR2]; omega) (by simp [gramR2]; omega)
    (by simp [gramR2]; omega)
  push_cast at h
  rw [h, shellCount_gramR2 m hm]

theorem shells_gramI12 (m : ℕ) (hm : m < 9) :
    gramI12.lattice.representationNumber (2 * m) = shellsI12.getD m 0 := by
  have h := gramI12.representationNumber_eq_shellCount (2 * m) 2 2 1 1
    (by simp [gramI12]; omega) (by simp [gramI12]; omega) (by simp [gramI12]; omega)
    (by simp [gramI12]; omega)
  push_cast at h
  rw [h, shellCount_gramI12 m hm]

/-! ### Lifting `η(4z)²η(8z)²` from `Γ₁(32)` to `Γ₀(32)` -/

private theorem eta32Form_mem_cuspFormCharSpace_one :
    eta32Form ∈ cuspFormCharSpace (N := 32) 2 (1 : (ZMod 32)ˣ →* ℂˣ) := by
  rw [mem_cuspFormCharSpace_one_iff]
  rintro - ⟨γ, hγ, rfl⟩
  have hslash := etaQuotient_slash_eq_smul (N := 32) (r := r32) (k := 2)
    (by rw [divisors_32]; decide) (by rw [divisors_32]; decide) (by rw [divisors_32]; decide) hγ
  have hcop : IsCoprime (γ 1 1) (32 : ℤ) := by
    have hrow := γ.isCoprime_row 1
    obtain ⟨t, ht⟩ := mem_Gamma0_iff_dvd.mp hγ
    exact (hrow.symm.of_isCoprime_of_dvd_right ⟨t, ht⟩)
  have h1 : (kroneckerSym (-1) (γ 1 1) : ℂ) ^ (2 : ℤ) = 1 := by
    rw [zpow_two, ← sq]
    exact sq_intCast_kroneckerSym_eq_one (by simp)
  have h4 : (kroneckerSym ((4 : ℕ) : ℤ) (γ 1 1) : ℂ) ^ (2 : ℤ) = 1 := by
    rw [zpow_two, ← sq]
    exact sq_intCast_kroneckerSym_eq_one (Int.isCoprime_iff_gcd_eq_one.mp
      (hcop.symm.of_isCoprime_of_dvd_left (by norm_num : (4 : ℤ) ∣ 32)))
  have h8 : (kroneckerSym ((8 : ℕ) : ℤ) (γ 1 1) : ℂ) ^ (2 : ℤ) = 1 := by
    rw [zpow_two, ← sq]
    exact sq_intCast_kroneckerSym_eq_one (Int.isCoprime_iff_gcd_eq_one.mp
      (hcop.symm.of_isCoprime_of_dvd_left (by norm_num : (8 : ℤ) ∣ 32)))
  have hchi : (kroneckerSym (-1) (γ 1 1) : ℂ) ^ (2 : ℤ) *
      ∏ δ ∈ Nat.divisors 32, (kroneckerSym δ (γ 1 1) : ℂ) ^ r32 δ = 1 := by
    rw [divisors_32]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
      r32, show (1 : ℕ) ≠ 4 by decide, show (1 : ℕ) ≠ 8 by decide,
      show (2 : ℕ) ≠ 4 by decide, show (2 : ℕ) ≠ 8 by decide,
      show (4 : ℕ) ≠ 8 by decide, show (8 : ℕ) ≠ 4 by decide,
      show (16 : ℕ) ≠ 4 by decide, show (16 : ℕ) ≠ 8 by decide,
      show (32 : ℕ) ≠ 4 by decide, show (32 : ℕ) ≠ 8 by decide,
      or_self, or_true, true_or, ↓reduceIte, zpow_zero, one_mul, mul_one,
      not_false_eq_true, Nat.reduceEqDiff]
    rw [h1, h4, h8, mul_one, mul_one]
  rw [hchi, one_smul] at hslash
  rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash]
  exact hslash

/-- **`η(4z)²η(8z)²` as a cusp form of weight 2 on `Γ₀(32)`** (trivial nebentypus). -/
noncomputable def eta32FormGamma0 : CuspForm ((Gamma0 32).map (mapGL ℝ)) 2 :=
  cuspFormCharSpaceOneEquiv 32 2 ⟨eta32Form, eta32Form_mem_cuspFormCharSpace_one⟩

theorem coe_eta32FormGamma0 : ⇑eta32FormGamma0 = ⇑eta32Form :=
  coe_cuspFormCharSpaceOneEquiv_apply _

theorem qExpansion_eta32FormGamma0_coeff (m : ℕ) :
    (qExpansion 1 eta32FormGamma0).coeff m = ((eta32Series.coeff m : ℤ) : ℂ) := by
  have : qExpansion 1 eta32FormGamma0 = qExpansion 1 eta32Form := by
    simp only [qExpansion, coe_eta32FormGamma0]
  rw [this, qExpansion_eta32Form_coeff]

/-! ### Sturm bound on `M₂(Γ₀(32))` and the basis problem -/

/-- The `m`-th `q`-coefficient as a `ℂ`-linear form on `M₂(Γ₀(32))`. -/
noncomputable def coeff32 (m : ℕ) : ModularForm ((Gamma0 32).map (mapGL ℝ)) 2 →ₗ[ℂ] ℂ where
  toFun f := (qExpansion 1 f).coeff m
  map_add' f g := by
    rw [FunLike.coe_add, ModularForm.qExpansion_add one_pos
      (TauCeti.one_mem_strictPeriods_Gamma0_map 32) f g, map_add]
  map_smul' a f := by
    rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos
      (TauCeti.one_mem_strictPeriods_Gamma0_map 32) a f, PowerSeries.coeff_smul, smul_eq_mul,
      RingHom.id_apply, smul_eq_mul]

theorem coeff32_apply (m : ℕ) (f : ModularForm ((Gamma0 32).map (mapGL ℝ)) 2) :
    coeff32 m f = (qExpansion 1 f).coeff m := rfl

theorem coeff32_thetaForm (c : Gram32) (m : ℕ) :
    coeff32 m c.thetaForm = (c.lattice.representationNumber (2 * m) : ℂ) :=
  c.qExpansion_thetaForm_coeff m

private theorem Gamma0_32_index : (Gamma0 32).index = 48 := by
  simpa using Gamma0_prime_power_index 2 Nat.prime_two 5 (by norm_num)

/-- **Sturm bound for `M₂(Γ₀(32))`**: vanishing of `q⁰..q⁸` (`9` coefficients, as `2·48/12 = 8`)
forces the modular form to vanish identically. -/
theorem modForm32_eq_zero_of_coeff (g : ModularForm ((Gamma0 32).map (mapGL ℝ)) 2)
    (h : ∀ i < 9, coeff32 i g = 0) : g = 0 := by
  apply ModularForm.sturm_bound_finiteIndex_SL2Z
  rw [CongruenceSubgroup.strictWidthInfty_Gamma0, Gamma0_32_index]
  refine lt_of_lt_of_le (b := ((9 : ℕ) : ℕ∞)) ?_
    (PowerSeries.nat_le_order _ _ fun i hi ↦ by exact_mod_cast h i hi)
  exact_mod_cast (by decide : ((2 : ℤ) * (48 : ℤ)).toNat / 12 < 9)

/-- **`3·θ₂ = θ₁ + 2·θ₁₂`** on `M₂(Γ₀(32))`. -/
theorem theta_relation32 :
    (3 : ℂ) • gramR2.thetaForm = gramR1.thetaForm + (2 : ℂ) • gramI12.thetaForm := by
  rw [← sub_eq_zero]
  apply modForm32_eq_zero_of_coeff
  intro i hi
  rw [map_sub, map_add, map_smul, map_smul, coeff32_thetaForm, coeff32_thetaForm,
    coeff32_thetaForm, shells_gramR1 i hi, shells_gramR2 i hi, shells_gramI12 i hi]
  interval_cases i <;> simp [shellsR1, shellsR2, shellsI12] <;> norm_num

/-- The cusp-form combination `(θ₁ − θ₁₂)/6 ∈ M₂(Γ₀(32))`. -/
noncomputable def form32 : ModularForm ((Gamma0 32).map (mapGL ℝ)) 2 :=
  (1 / 6 : ℂ) • (gramR1.thetaForm - gramI12.thetaForm)

private theorem eta32Series_coeff_one : eta32Series.coeff 1 = 1 := by
  rw [coeff_eta32Series 0 0 le_rfl]
  decide

private theorem eta32Series_coeff_five : eta32Series.coeff 5 = -2 := by
  have h := coeff_eta32Series_prime (p := 5) (by decide) (m₀ := 1) (k := 1)
    (by norm_num) (by norm_num)
  linarith

/-- **Level-32 Brandt basis problem**: `(θ₁ − θ₁₂)/6 = η(4z)²η(8z)²`. -/
theorem form32_eq : form32 = CuspForm.toModularFormₗ eta32FormGamma0 := by
  rw [← sub_eq_zero]
  apply modForm32_eq_zero_of_coeff
  intro i hi
  have hc : coeff32 i (CuspForm.toModularFormₗ eta32FormGamma0) =
      ((eta32Series.coeff i : ℤ) : ℂ) := qExpansion_eta32FormGamma0_coeff i
  rw [map_sub, form32, map_smul, map_sub, coeff32_thetaForm, coeff32_thetaForm, hc,
    shells_gramR1 i hi, shells_gramI12 i hi, smul_eq_mul]
  interval_cases i
  · simp [shellsR1, shellsI12, coeff_eta32Series_of_mod_four (n := 0) (by decide)]
  · simp [shellsR1, shellsI12, eta32Series_coeff_one]
  · simp [shellsR1, shellsI12, coeff_eta32Series_of_mod_four (n := 2) (by decide)]
  · simp [shellsR1, shellsI12, coeff_eta32Series_of_mod_four (n := 3) (by decide)]
  · simp [shellsR1, shellsI12, coeff_eta32Series_of_mod_four (n := 4) (by decide)]
  · simp [shellsR1, shellsI12, eta32Series_coeff_five]; norm_num
  · simp [shellsR1, shellsI12, coeff_eta32Series_of_mod_four (n := 6) (by decide)]
  · simp [shellsR1, shellsI12, coeff_eta32Series_of_mod_four (n := 7) (by decide)]
  · simp [shellsR1, shellsI12, coeff_eta32Series_of_mod_four (n := 8) (by decide)]

/-- The mass-weighted genus Eisenstein series `E₃₂ = θ₁/6 + θ₁₂/2` (constant term `2/3`). -/
noncomputable def eis32 : ModularForm ((Gamma0 32).map (mapGL ℝ)) 2 :=
  (1 / 6 : ℂ) • gramR1.thetaForm + (1 / 2 : ℂ) • gramI12.thetaForm

/-- Explicit expression of `E₃₂` as a linear combination of `correctedE2` at levels
dividing `32`. -/
noncomputable def eis32Explicit : ModularForm ((Gamma0 32).map (mapGL ℝ)) 2 :=
  (-1 / 16 : ℂ) • correctedE2AtLevel 32 ⟨2, by decide⟩ +
  (1 / 16 : ℂ) • correctedE2AtLevel 32 ⟨4, by decide⟩ +
  (-1 / 16 : ℂ) • correctedE2AtLevel 32 ⟨8, by decide⟩ +
  (1 / 16 : ℂ) • correctedE2AtLevel 32 ⟨16, by decide⟩ +
  (-1 / 24 : ℂ) • correctedE2AtLevel 32 ⟨32, by decide⟩

/-- **`θ₁/6 + θ₁₂/2` is an explicit level-32 Eisenstein series** (combination of `correctedE2` at
levels `2, 4, 8, 16, 32`). -/
theorem eis32_eq : eis32 = eis32Explicit := by
  rw [← sub_eq_zero]
  apply modForm32_eq_zero_of_coeff
  intro i hi
  have hs : ∀ k < 9, (σ 1 k : ℕ) = [0, 1, 3, 4, 7, 6, 12, 8, 15].getD k 0 := by decide
  rw [map_sub, eis32, eis32Explicit, map_add, map_add, map_add, map_add, map_add,
    map_smul, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul,
    coeff32_thetaForm, coeff32_thetaForm, shells_gramR1 i hi, shells_gramI12 i hi]
  simp only [coeff32_apply, qExpansion_coeff_correctedE2AtLevel, smul_eq_mul]
  interval_cases i <;> simp [shellsR1, shellsI12, hs] <;> norm_num

/-! ### Exact coefficient identities and Brandt matrices at level 32 -/

/-! ### Gross's height-pairing form at level 32 -/

/-- **`∑_m ⟨c, T_m c⟩ q^m`** for `c = c₁ e₁ + c₂ e₂` (`⟨eᵢ, eⱼ⟩ = wᵢ δᵢⱼ`, `w = (3, 1)`):
`½(c₁² θ₁ + 2 c₁ c₂ θ₁₂ + c₂² θ₂)`. -/
noncomputable def grossTheta32 (c₁ c₂ : ℚ) : ModularForm ((Gamma0 32).map (mapGL ℝ)) 2 :=
  ((c₁ ^ 2 / 2 : ℚ) : ℂ) • gramR1.thetaForm + ((c₁ * c₂ : ℚ) : ℂ) • gramI12.thetaForm +
    ((c₂ ^ 2 / 2 : ℚ) : ℂ) • gramR2.thetaForm

/-- **Brandt splitting of Gross's height-pairing form at level 32**:
`grossTheta32 c₁ c₂ = (3/4)(c₁ + c₂)²·E₃₂ + ((3c₁ − c₂)²/4)·f₃₂`. -/
theorem grossTheta32_eq (c₁ c₂ : ℚ) :
    grossTheta32 c₁ c₂ = ((3 / 4 * (c₁ + c₂) ^ 2 : ℚ) : ℂ) • eis32 +
      (((3 * c₁ - c₂) ^ 2 / 4 : ℚ) : ℂ) • form32 := by
  ext τ
  have h := congrArg (fun f : ModularForm ((Gamma0 32).map (mapGL ℝ)) 2 ↦ f τ) theta_relation32
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
  simp only [grossTheta32, eis32, form32, FunLike.coe_add, FunLike.coe_smul, FunLike.coe_sub,
    Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  push_cast
  linear_combination ((c₂ : ℂ) ^ 2 / 6) * h

/-! ## Section 3: Exact `ℤ³` bijection and Tunnell's coefficients for `n ≡ 3 (mod 8)` -/

/-- Embeddings of `O_{-n}` into `R₁`. -/
def embR1 (n : ℕ) : Set (Fin 4 → ℤ) := embSet basisR1 (-(n : ℤ))

/-- Embeddings of `O_{-n}` into `R₂`. -/
def embR2 (n : ℕ) : Set (Fin 4 → ℤ) := embSet basisR2 (-(n : ℤ))

/-- `e₁(n) = #Emb(O_{-n}, R₁)`. -/
noncomputable def e1 (n : ℕ) : ℕ := (embR1 n).ncard

/-- `e₂(n) = #Emb(O_{-n}, R₂)`. -/
noncomputable def e2 (n : ℕ) : ℕ := (embR2 n).ncard

private def S_R1 : Matrix (Fin 3) (Fin 3) ℤ := !![3, 8, 8; 8, 64, 0; 8, 0, 64]
private def S_R2 : Matrix (Fin 3) (Fin 3) ℤ := !![19, -24, -24; -24, 64, 0; -24, 0, 64]

private def Q_R1 (x : Fin 4 → ℤ) : ℤ :=
  2 * x 0 ^ 2 - 2 * x 0 * x 1 + 2 * x 1 ^ 2 + 8 * x 1 * x 2 + 8 * x 1 * x 3 +
    32 * x 2 ^ 2 + 32 * x 3 ^ 2

private def Q_R2 (x : Fin 4 → ℤ) : ℤ :=
  2 * x 0 ^ 2 - 2 * x 0 * x 1 + 10 * x 1 ^ 2 - 24 * x 1 * x 2 - 24 * x 1 * x 3 +
    32 * x 2 ^ 2 + 32 * x 3 ^ 2

private theorem tf_S_R1 (a b c : ℤ) :
    tf S_R1 a b c = (a + 8 * b) ^ 2 + (a + 8 * c) ^ 2 + a ^ 2 := by
  simp [tf, S_R1]
  ring

private theorem tf_S_R2 (a b c : ℤ) :
    tf S_R2 a b c = (-3 * a + 8 * b) ^ 2 + (-3 * a + 8 * c) ^ 2 + a ^ 2 := by
  simp [tf, S_R2]
  ring

private theorem ncard_embR1_eq_tern {n : ℕ} (hn : 0 < n) :
    e1 n = (ternSet S_R1 n).ncard := by
  have h := ncard_embSet_eq (b := basisR1) (S := S_R1) (fun a _ _ ↦ -a) Q_R1
    (fun x ↦ by rw [ofCoord_R1]; push_cast; ring)
    (fun x ↦ by rw [ofCoord_R1, nrd, Q_R1]; push_cast; ring)
    (fun x ↦ by rw [Q_R1, tf_S_R1]; ring)
    (fun x ↦ ⟨x 0 ^ 2 - x 0 * x 1 + x 1 ^ 2 + 4 * x 1 * x 2 + 4 * x 1 * x 3 +
      16 * x 2 ^ 2 + 16 * x 3 ^ 2, by rw [Q_R1]; ring⟩)
    (D := -(n : ℤ)) (by omega)
  simpa [e1, embR1] using h

private theorem ncard_embR2_eq_tern {n : ℕ} (hn : 0 < n) :
    e2 n = (ternSet S_R2 n).ncard := by
  have h := ncard_embSet_eq (b := basisR2) (S := S_R2) (fun a _ _ ↦ -a) Q_R2
    (fun x ↦ by rw [ofCoord_R2]; push_cast; ring)
    (fun x ↦ by rw [ofCoord_R2, nrd, Q_R2]; push_cast; ring)
    (fun x ↦ by rw [Q_R2, tf_S_R2]; ring)
    (fun x ↦ ⟨x 0 ^ 2 - x 0 * x 1 + 5 * x 1 ^ 2 - 12 * x 1 * x 2 - 12 * x 1 * x 3 +
      16 * x 2 ^ 2 + 16 * x 3 ^ 2, by rw [Q_R2]; ring⟩)
    (D := -(n : ℤ)) (by omega)
  simpa [e2, embR2] using h

/-- The set `C₁(n) = {(x, y, z) ∈ ℤ³ : x² + y² + z² = n, x ≡ y ≡ z (mod 8)}`. -/
def setMod8Eq (n : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {v | v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = n ∧ v.1 % 8 = v.2.2 % 8 ∧ v.2.1 % 8 = v.2.2 % 8}

/-- The set `C₂(n) = {(x, y, z) ∈ ℤ³ : x² + y² + z² = n, x ≡ y ≡ z + 4 (mod 8)}`. -/
def setMod8Shift (n : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {v | v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = n ∧
    v.1 % 8 = (v.2.2 + 4) % 8 ∧ v.2.1 % 8 = (v.2.2 + 4) % 8}

/-- **`e₁(n) = #{(x, y, z) ∈ ℤ³ : x² + y² + z² = n, x ≡ y ≡ z (mod 8)}`** for `n ≡ 3 (mod 8)`. -/
theorem e1_eq_ncard_mod8 {n : ℕ} (hn : n % 8 = 3) : e1 n = (setMod8Eq n).ncard := by
  rw [ncard_embR1_eq_tern (by omega)]
  refine Set.ncard_congr (fun y _ ↦ (y.1 + 8 * y.2.1, y.1 + 8 * y.2.2, y.1)) ?_ ?_ ?_
  · rintro ⟨a, b, c⟩ hy
    simp only [ternSet, Set.mem_ofPred_eq, tf_S_R1] at hy
    exact ⟨hy, by dsimp only; omega, by dsimp only; omega⟩
  · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ _ _ h
    simp only [Prod.mk.injEq] at h
    ext <;> simp <;> omega
  · rintro ⟨x, y, z⟩ ⟨hsq, hx, hy⟩
    dsimp only at hsq hx hy
    refine ⟨(z, (x - z) / 8, (y - z) / 8), ?_, ?_⟩
    · simp only [ternSet, Set.mem_ofPred_eq, tf_S_R1]
      have hx' : z + 8 * ((x - z) / 8) = x := by omega
      have hy' : z + 8 * ((y - z) / 8) = y := by omega
      rw [hx', hy']
      exact hsq
    · simp only [Prod.mk.injEq]
      exact ⟨by omega, by omega, trivial⟩

/-- **`e₂(n) = #{(x, y, z) ∈ ℤ³ : x² + y² + z² = n, x ≡ y ≡ z + 4 (mod 8)}`**
for `n ≡ 3 (mod 8)`. -/
theorem e2_eq_ncard_mod8 {n : ℕ} (hn : n % 8 = 3) : e2 n = (setMod8Shift n).ncard := by
  rw [ncard_embR2_eq_tern (by omega)]
  refine Set.ncard_congr (fun y _ ↦ (-3 * y.1 + 8 * y.2.1, -3 * y.1 + 8 * y.2.2, y.1)) ?_ ?_ ?_
  · rintro ⟨a, b, c⟩ hy
    simp only [ternSet, Set.mem_ofPred_eq, tf_S_R2] at hy
    obtain ⟨_, _, ha⟩ := odd_of_sum_sq hy (by omega)
    exact ⟨hy, by dsimp only; omega, by dsimp only; omega⟩
  · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ _ _ h
    simp only [Prod.mk.injEq] at h
    ext <;> simp <;> omega
  · rintro ⟨x, y, z⟩ ⟨hsq, hx, hy⟩
    dsimp only at hsq hx hy
    obtain ⟨_, _, hz⟩ := odd_of_sum_sq hsq (by omega)
    refine ⟨(z, (x + 3 * z) / 8, (y + 3 * z) / 8), ?_, ?_⟩
    · simp only [ternSet, Set.mem_ofPred_eq, tf_S_R2]
      have hx' : -3 * z + 8 * ((x + 3 * z) / 8) = x := by omega
      have hy' : -3 * z + 8 * ((y + 3 * z) / 8) = y := by omega
      rw [hx', hy']
      exact hsq
    · simp only [Prod.mk.injEq]
      exact ⟨by omega, by omega, trivial⟩

private theorem finite_sum_sq_box (a b c n : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    {v : ℤ × ℤ × ℤ | a * v.1 ^ 2 + b * v.2.1 ^ 2 + c * v.2.2 ^ 2 = n}.Finite := by
  let B : Finset (ℤ × ℤ × ℤ) :=
    Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n
  refine B.finite_toSet.subset fun v hv ↦ ?_
  simp only [Set.mem_ofPred_eq] at hv
  have h1 : v.1 ^ 2 ≤ n := by nlinarith [sq_nonneg v.1, sq_nonneg v.2.1, sq_nonneg v.2.2]
  have h2 : v.2.1 ^ 2 ≤ n := by nlinarith [sq_nonneg v.1, sq_nonneg v.2.1, sq_nonneg v.2.2]
  have h3 : v.2.2 ^ 2 ≤ n := by nlinarith [sq_nonneg v.1, sq_nonneg v.2.1, sq_nonneg v.2.2]
  have hbnd : ∀ t : ℤ, t ^ 2 ≤ (n : ℤ) → -(n : ℤ) ≤ t ∧ t ≤ n := fun t ht ↦ by
    constructor <;> nlinarith [sq_nonneg (t - 1), sq_nonneg (t + 1)]
  simp only [B, Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc]
  exact ⟨hbnd v.1 h1, hbnd v.2.1 h2, hbnd v.2.2 h3⟩

private theorem finite_sub_three_sq (n : ℕ) (P : ℤ × ℤ × ℤ → Prop) :
    {v : ℤ × ℤ × ℤ | v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = n ∧ P v}.Finite :=
  (finite_sum_sq_box 1 1 1 n one_pos one_pos one_pos).subset fun v hv ↦ by
    simpa using hv.1

/-- The set `A_32(n) = {(x, y, z) ∈ ℤ³ : x² + y² + z² = n, x ≡ y (mod 8)}`. -/
private def setA32 (n : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {v | v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = n ∧ v.1 % 8 = v.2.1 % 8}

/-- The set `A_8(n) = {(x, y, z) ∈ ℤ³ : x² + y² + z² = n, x ≡ y (mod 4)}`. -/
private def setA8 (n : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {v | v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = n ∧ v.1 % 4 = v.2.1 % 4}

/-- The difference `A_8(n) \ A_32(n) = {x² + y² + z² = n, x ≡ y + 4 (mod 8)}`. -/
private def setA8Diff (n : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {v | v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = n ∧ v.1 % 8 = (v.2.1 + 4) % 8}

private theorem ncard_tunnell32_eq_A32 {n : ℕ} (hn : n % 8 = 3) :
    {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * v.2.1 ^ 2 + 32 * v.2.2 ^ 2 = n}.ncard = (setA32 n).ncard := by
  refine Set.ncard_congr (fun v _ ↦ (v.2.1 + 4 * v.2.2, v.2.1 - 4 * v.2.2, v.1)) ?_ ?_ ?_
  · rintro ⟨X, Y, w⟩ hv
    simp only [Set.mem_ofPred_eq] at hv
    exact ⟨by dsimp only; linear_combination hv, by dsimp only; omega⟩
  · rintro ⟨X, Y, w⟩ ⟨X', Y', w'⟩ _ _ h
    simp only [Prod.mk.injEq] at h
    ext <;> simp <;> omega
  · rintro ⟨x, y, z⟩ ⟨hsq, hxy⟩
    dsimp only at hsq hxy
    obtain ⟨hx, hy, hz⟩ := odd_of_sum_sq hsq (by omega)
    set Y : ℤ := (x + y) / 2
    set w : ℤ := (x - y) / 8
    have h1 : Y + 4 * w = x := by omega
    have h2 : Y - 4 * w = y := by omega
    refine ⟨(z, Y, w), ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq]
      rw [← h1, ← h2] at hsq
      linear_combination hsq
    · simp only [Prod.mk.injEq]
      exact ⟨h1, h2, trivial⟩

private theorem ncard_tunnell8_eq_A8 {n : ℕ} (hn : n % 8 = 3) :
    {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = n}.ncard = (setA8 n).ncard := by
  refine Set.ncard_congr (fun v _ ↦ (v.2.1 + 2 * v.2.2, v.2.1 - 2 * v.2.2, v.1)) ?_ ?_ ?_
  · rintro ⟨X, Y, Z⟩ hv
    simp only [Set.mem_ofPred_eq] at hv
    exact ⟨by dsimp only; linear_combination hv, by dsimp only; omega⟩
  · rintro ⟨X, Y, Z⟩ ⟨X', Y', Z'⟩ _ _ h
    simp only [Prod.mk.injEq] at h
    ext <;> simp <;> omega
  · rintro ⟨x, y, z⟩ ⟨hsq, hxy⟩
    dsimp only at hsq hxy
    obtain ⟨hx, hy, hz⟩ := odd_of_sum_sq hsq (by omega)
    set Y : ℤ := (x + y) / 2
    set Z : ℤ := (x - y) / 4
    have h1 : Y + 2 * Z = x := by omega
    have h2 : Y - 2 * Z = y := by omega
    refine ⟨(z, Y, Z), ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq]
      rw [← h1, ← h2] at hsq
      linear_combination hsq
    · simp only [Prod.mk.injEq]
      exact ⟨h1, h2, trivial⟩

private theorem mod8_odd_cases {a b : ℤ} (ha : a % 2 = 1) (hb : b % 2 = 1) :
    a % 8 = b % 8 ∨ a % 8 = (b + 4) % 8 ∨ a % 8 = (-b) % 8 ∨ a % 8 = (-b + 4) % 8 := by
  have ha8 : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
  have hb8 : b % 8 = 1 ∨ b % 8 = 3 ∨ b % 8 = 5 ∨ b % 8 = 7 := by omega
  rcases ha8 with h1 | h1 | h1 | h1 <;> rcases hb8 with h2 | h2 | h2 | h2 <;>
    first | (left; omega) | (right; left; omega) | (right; right; left; omega) |
      (right; right; right; omega)

private theorem ncard_A32_eq {n : ℕ} (hn : n % 8 = 3) :
    (setA32 n).ncard = 2 * (e1 n + e2 n) := by
  rw [e1_eq_ncard_mod8 hn, e2_eq_ncard_mod8 hn]
  let C1 := setMod8Eq n
  let C2 := setMod8Shift n
  let C3 : Set (ℤ × ℤ × ℤ) := {v | v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = n ∧
    v.1 % 8 = (-v.2.2) % 8 ∧ v.2.1 % 8 = (-v.2.2) % 8}
  let C4 : Set (ℤ × ℤ × ℤ) := {v | v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = n ∧
    v.1 % 8 = (-v.2.2 + 4) % 8 ∧ v.2.1 % 8 = (-v.2.2 + 4) % 8}
  have h13 : C3.ncard = C1.ncard := by
    refine Set.ncard_congr (fun v _ ↦ (v.1, v.2.1, -v.2.2)) ?_ ?_ ?_
    · rintro ⟨x, y, z⟩ ⟨hsq, hx, hy⟩
      dsimp only at hsq hx hy
      exact ⟨by dsimp only; linear_combination hsq, hx, hy⟩
    · rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ _ _ h; simp only [Prod.mk.injEq] at h; ext <;> simp <;> omega
    · rintro ⟨x, y, z⟩ ⟨hsq, hx, hy⟩
      dsimp only at hsq hx hy
      exact ⟨(x, y, -z), ⟨by dsimp only; linear_combination hsq,
        by dsimp only; simpa using hx, by dsimp only; simpa using hy⟩, by simp⟩
  have h24 : C4.ncard = C2.ncard := by
    refine Set.ncard_congr (fun v _ ↦ (v.1, v.2.1, -v.2.2)) ?_ ?_ ?_
    · rintro ⟨x, y, z⟩ ⟨hsq, hx, hy⟩
      dsimp only at hsq hx hy
      exact ⟨by dsimp only; linear_combination hsq, hx, hy⟩
    · rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ _ _ h; simp only [Prod.mk.injEq] at h; ext <;> simp <;> omega
    · rintro ⟨x, y, z⟩ ⟨hsq, hx, hy⟩
      dsimp only at hsq hx hy
      exact ⟨(x, y, -z), ⟨by dsimp only; linear_combination hsq,
        by dsimp only; simpa using hx, by dsimp only; simpa using hy⟩, by simp⟩
  have hunion : setA32 n = (C1 ∪ C2) ∪ (C3 ∪ C4) := by
    ext ⟨x, y, z⟩
    simp only [setA32, C1, C2, C3, C4, setMod8Eq, setMod8Shift, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hsq, hxy⟩
      obtain ⟨hx, _, hz⟩ := odd_of_sum_sq hsq (by omega)
      rcases mod8_odd_cases hx hz with h | h | h | h
      · exact Or.inl (Or.inl ⟨hsq, h, by omega⟩)
      · exact Or.inl (Or.inr ⟨hsq, h, by omega⟩)
      · exact Or.inr (Or.inl ⟨hsq, h, by omega⟩)
      · exact Or.inr (Or.inr ⟨hsq, h, by omega⟩)
    · rintro ((⟨hsq, hx, hy⟩ | ⟨hsq, hx, hy⟩) | (⟨hsq, hx, hy⟩ | ⟨hsq, hx, hy⟩)) <;>
        exact ⟨hsq, by omega⟩
  have hd12 : Disjoint C1 C2 := Set.disjoint_left.mpr fun ⟨x, y, z⟩ h1 h2 ↦ by
    simp only [C1, C2, setMod8Eq, setMod8Shift, Set.mem_ofPred_eq] at h1 h2; omega
  have hd34 : Disjoint C3 C4 := Set.disjoint_left.mpr fun ⟨x, y, z⟩ h1 h2 ↦ by
    simp only [C3, C4, Set.mem_ofPred_eq] at h1 h2; omega
  have hd1234 : Disjoint (C1 ∪ C2) (C3 ∪ C4) := Set.disjoint_left.mpr fun ⟨x, y, z⟩ h1 h2 ↦ by
    simp only [C1, C2, C3, C4, setMod8Eq, setMod8Shift, Set.mem_union, Set.mem_ofPred_eq] at h1 h2
    rcases h1 with ⟨hsq, hx, _⟩ | ⟨hsq, hx, _⟩ <;>
    obtain ⟨_, _, hz⟩ := odd_of_sum_sq hsq (by omega) <;>
    rcases h2 with ⟨_, hx', _⟩ | ⟨_, hx', _⟩ <;> omega
  have hf1 : C1.Finite := finite_sub_three_sq n _
  have hf2 : C2.Finite := finite_sub_three_sq n _
  have hf3 : C3.Finite := finite_sub_three_sq n _
  have hf4 : C4.Finite := finite_sub_three_sq n _
  rw [hunion, Set.ncard_union_eq hd1234 (hf1.union hf2) (hf3.union hf4),
    Set.ncard_union_eq hd12 hf1 hf2, Set.ncard_union_eq hd34 hf3 hf4, h13, h24]
  dsimp only [C1, C2]
  omega

private theorem ncard_A8Diff_eq {n : ℕ} (hn : n % 8 = 3) :
    (setA8Diff n).ncard = 4 * e2 n := by
  rw [e2_eq_ncard_mod8 hn]
  let C2 := setMod8Shift n
  let D1 : Set (ℤ × ℤ × ℤ) := {v | v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = n ∧
    v.1 % 8 = v.2.2 % 8 ∧ v.2.1 % 8 = (v.2.2 + 4) % 8}
  let D2 : Set (ℤ × ℤ × ℤ) := {v | v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = n ∧
    v.1 % 8 = (v.2.2 + 4) % 8 ∧ v.2.1 % 8 = v.2.2 % 8}
  let D3 : Set (ℤ × ℤ × ℤ) := {v | v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = n ∧
    v.1 % 8 = (-v.2.2) % 8 ∧ v.2.1 % 8 = (-v.2.2 + 4) % 8}
  let D4 : Set (ℤ × ℤ × ℤ) := {v | v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2 = n ∧
    v.1 % 8 = (-v.2.2 + 4) % 8 ∧ v.2.1 % 8 = (-v.2.2) % 8}
  have hD1 : D1.ncard = C2.ncard := by
    refine Set.ncard_congr (fun v _ ↦ (v.1, v.2.2, v.2.1)) ?_ ?_ ?_
    · rintro ⟨x, y, z⟩ ⟨hsq, hx, hy⟩
      dsimp only at hsq hx hy
      exact ⟨by dsimp only; linear_combination hsq, by dsimp only; omega, by dsimp only; omega⟩
    · rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ _ _ h; simp only [Prod.mk.injEq] at h; ext <;> simp <;> omega
    · rintro ⟨x, y, z⟩ ⟨hsq, hx, hy⟩
      dsimp only at hsq hx hy
      exact ⟨(x, z, y), ⟨by dsimp only; linear_combination hsq,
        by dsimp only; omega, by dsimp only; omega⟩, rfl⟩
  have hD2 : D2.ncard = C2.ncard := by
    refine Set.ncard_congr (fun v _ ↦ (v.2.1, v.2.2, v.1)) ?_ ?_ ?_
    · rintro ⟨x, y, z⟩ ⟨hsq, hx, hy⟩
      dsimp only at hsq hx hy
      exact ⟨by dsimp only; linear_combination hsq, by dsimp only; omega, by dsimp only; omega⟩
    · rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ _ _ h; simp only [Prod.mk.injEq] at h; ext <;> simp <;> omega
    · rintro ⟨x, y, z⟩ ⟨hsq, hx, hy⟩
      dsimp only at hsq hx hy
      exact ⟨(z, x, y), ⟨by dsimp only; linear_combination hsq,
        by dsimp only; omega, by dsimp only; omega⟩, rfl⟩
  have hD3 : D3.ncard = C2.ncard := by
    refine Set.ncard_congr (fun v _ ↦ (v.1, -v.2.2, v.2.1)) ?_ ?_ ?_
    · rintro ⟨x, y, z⟩ ⟨hsq, hx, hy⟩
      dsimp only at hsq hx hy
      exact ⟨by dsimp only; linear_combination hsq, by dsimp only; omega, by dsimp only; omega⟩
    · rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ _ _ h; simp only [Prod.mk.injEq] at h; ext <;> simp <;> omega
    · rintro ⟨x, y, z⟩ ⟨hsq, hx, hy⟩
      dsimp only at hsq hx hy
      exact ⟨(x, z, -y), ⟨by dsimp only; linear_combination hsq,
        by dsimp only; simp; omega, by dsimp only; simp; omega⟩, by simp⟩
  have hD4 : D4.ncard = C2.ncard := by
    refine Set.ncard_congr (fun v _ ↦ (v.2.1, -v.2.2, v.1)) ?_ ?_ ?_
    · rintro ⟨x, y, z⟩ ⟨hsq, hx, hy⟩
      dsimp only at hsq hx hy
      exact ⟨by dsimp only; linear_combination hsq, by dsimp only; omega, by dsimp only; omega⟩
    · rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ _ _ h; simp only [Prod.mk.injEq] at h; ext <;> simp <;> omega
    · rintro ⟨x, y, z⟩ ⟨hsq, hx, hy⟩
      dsimp only at hsq hx hy
      exact ⟨(z, x, -y), ⟨by dsimp only; linear_combination hsq,
        by dsimp only; simp; omega, by dsimp only; simp; omega⟩, by simp⟩
  have hunion : setA8Diff n = (D1 ∪ D2) ∪ (D3 ∪ D4) := by
    ext ⟨x, y, z⟩
    simp only [setA8Diff, D1, D2, D3, D4, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hsq, hxy⟩
      obtain ⟨hx, _, hz⟩ := odd_of_sum_sq hsq (by omega)
      rcases mod8_odd_cases hx hz with h | h | h | h
      · exact Or.inl (Or.inl ⟨hsq, h, by omega⟩)
      · exact Or.inl (Or.inr ⟨hsq, h, by omega⟩)
      · exact Or.inr (Or.inl ⟨hsq, h, by omega⟩)
      · exact Or.inr (Or.inr ⟨hsq, h, by omega⟩)
    · rintro ((⟨hsq, hx, hy⟩ | ⟨hsq, hx, hy⟩) | (⟨hsq, hx, hy⟩ | ⟨hsq, hx, hy⟩)) <;>
        exact ⟨hsq, by omega⟩
  have hd12 : Disjoint D1 D2 := Set.disjoint_left.mpr fun ⟨x, y, z⟩ h1 h2 ↦ by
    simp only [D1, D2, Set.mem_ofPred_eq] at h1 h2; omega
  have hd34 : Disjoint D3 D4 := Set.disjoint_left.mpr fun ⟨x, y, z⟩ h1 h2 ↦ by
    simp only [D3, D4, Set.mem_ofPred_eq] at h1 h2; omega
  have hd1234 : Disjoint (D1 ∪ D2) (D3 ∪ D4) := Set.disjoint_left.mpr fun ⟨x, y, z⟩ h1 h2 ↦ by
    simp only [D1, D2, D3, D4, Set.mem_union, Set.mem_ofPred_eq] at h1 h2
    rcases h1 with ⟨hsq, hx, _⟩ | ⟨hsq, hx, _⟩ <;>
    obtain ⟨_, _, hz⟩ := odd_of_sum_sq hsq (by omega) <;>
    rcases h2 with ⟨_, hx', _⟩ | ⟨_, hx', _⟩ <;> omega
  have hf1 : D1.Finite := finite_sub_three_sq n _
  have hf2 : D2.Finite := finite_sub_three_sq n _
  have hf3 : D3.Finite := finite_sub_three_sq n _
  have hf4 : D4.Finite := finite_sub_three_sq n _
  rw [hunion, Set.ncard_union_eq hd1234 (hf1.union hf2) (hf3.union hf4),
    Set.ncard_union_eq hd12 hf1 hf2, Set.ncard_union_eq hd34 hf3 hf4, hD1, hD2, hD3, hD4]
  dsimp only [C2]
  omega

/-- **`#{X² + 2Y² + 32w² = n} = 2 · (e₁(n) + e₂(n))`** for every `n ≡ 3 (mod 8)`. -/
theorem ncard_tunnell32_eq {n : ℕ} (hn : n % 8 = 3) :
    {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * v.2.1 ^ 2 + 32 * v.2.2 ^ 2 = n}.ncard =
      2 * (e1 n + e2 n) :=
  (ncard_tunnell32_eq_A32 hn).trans (ncard_A32_eq hn)

/-- **`#{X² + 2Y² + 8Z² = n} = 2 · e₁(n) + 6 · e₂(n)`** for every `n ≡ 3 (mod 8)`. -/
theorem ncard_tunnell8_eq {n : ℕ} (hn : n % 8 = 3) :
    {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = n}.ncard =
      2 * e1 n + 6 * e2 n := by
  rw [ncard_tunnell8_eq_A8 hn]
  have hunion : setA8 n = setA32 n ∪ setA8Diff n := by
    ext ⟨x, y, z⟩
    simp only [setA8, setA32, setA8Diff, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hsq, hxy⟩; omega
    · rintro (⟨hsq, hxy⟩ | ⟨hsq, hxy⟩) <;> exact ⟨hsq, by omega⟩
  have hdisj : Disjoint (setA32 n) (setA8Diff n) := Set.disjoint_left.mpr fun ⟨x, y, z⟩ h1 h2 ↦ by
    simp only [setA32, setA8Diff, Set.mem_ofPred_eq] at h1 h2; omega
  rw [hunion, Set.ncard_union_eq hdisj (finite_sub_three_sq n _) (finite_sub_three_sq n _),
    ncard_A32_eq hn, ncard_A8Diff_eq hn]
  omega

private theorem finsum_one_eq_ncard {S : Set (ℤ × ℤ × ℤ)} (hS : S.Finite) :
    (∑ᶠ v ∈ S, (1 : ℤ)) = (S.ncard : ℤ) := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hS, Finset.sum_const, nsmul_eq_mul, mul_one,
    Set.ncard_eq_toFinset_card S hS]

/-- **Headline `ℤ³` bijection**: for EVERY `n ≡ 3 (mod 8)`, Tunnell's weight-`3/2` coefficient
equals the difference of optimal embedding counts into `R₁` and `R₂`:
`coeff n (tunnellSeries 1) = e₁(n) − e₂(n)`. -/
theorem coeff_tunnellSeries_one_eq_emb_sub {n : ℕ} (hn : n % 8 = 3) :
    (tunnellSeries 1).coeff n = (e1 n : ℤ) - (e2 n : ℤ) := by
  have hodd : Odd n := ⟨n / 2, by omega⟩
  have h2 := two_mul_coeff_tunnellSeries 1 hodd
  simp only [Nat.cast_one, mul_one] at h2
  have h32f : {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * v.2.1 ^ 2 + 32 * v.2.2 ^ 2 = n}.Finite := by
    simpa using finite_sum_sq_box 1 2 32 n one_pos (by norm_num) (by norm_num)
  have h8f : {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = n}.Finite := by
    simpa using finite_sum_sq_box 1 2 8 n one_pos (by norm_num) (by norm_num)
  rw [finsum_one_eq_ncard h32f, finsum_one_eq_ncard h8f] at h2
  have h32 := ncard_tunnell32_eq hn
  have h8 := ncard_tunnell8_eq hn
  rw [h32, h8] at h2
  push_cast at h2
  linarith

/-- **Gross's height-pairing form at the Gross point `c_{-n}` (`n ≡ 3 (mod 8)`)**:
with `h = u · (e₁(n)/6 + e₂(n)/2)`,
`grossTheta32 (e₁ u / 6) (e₂ u / 2) = (3/4) h² · E₃₂ + (u² · c_n² / 16) · f₃₂`,
where `c_n = (tunnellSeries 1).coeff n` and `f₃₂ = η(4z)²η(8z)²`. -/
theorem grossTheta32_tunnell (u : ℚ) {n : ℕ} (hn : n % 8 = 3) :
    grossTheta32 ((e1 n : ℚ) * u / 6) ((e2 n : ℚ) * u / 2) =
      ((3 / 4 * (u * ((e1 n : ℚ) / 6 + (e2 n : ℚ) / 2)) ^ 2 : ℚ) : ℂ) • eis32 +
        ((u ^ 2 * (((tunnellSeries 1).coeff n : ℤ) : ℚ) ^ 2 / 16 : ℚ) : ℂ) •
          CuspForm.toModularFormₗ eta32FormGamma0 := by
  rw [grossTheta32_eq, form32_eq, coeff_tunnellSeries_one_eq_emb_sub hn]
  congr 3 <;> push_cast <;> ring

end TauTrack.GrossZagier.TunnellQuaternions
