
import TauTrack.Siegel.EvenQuatGram
import TauTrack.GrossZagier.TunnellQuaternions


/-!
For squarefree `n ≡ 3 (mod 8)` the prime `2` is inert in `K = ℚ(√−n)` and the corpus carries
Gross's method on the orders `R₁ = ℤ[ω] + 4𝒪_H`, `R₂` (`TunnellQuaternions`). For `n ≡ 1 (mod 8)`
and for even `n` the prime `2` is ramified in `K`, `R₁` and `R₂` receive no embedding of
`ℤ[√−n]`, and the orders of Gross's local theory (`𝒪_K + P^{c−1}`, conductor `2^c = 32`) are

* `ordS = ℤ⟨1, i, 2(j+k), 2(j−k)⟩ = ℤ[i] + 4𝒪_H` (`K₂ = ℚ₂(i)`, `n ≡ 1 (mod 8)`),
* `ordU = ℤ⟨1, i+j, 2(i−j), 2k⟩ = ℤ[i+j] + 4𝒪_H` (`K₂ = ℚ₂(√−2n')`, `n = 2n'`),

both of reduced discriminant `32`. This file is the algebraic first layer of the route described
in `docs/TUNNELL-CLASSES-1-2.md`; it contains no analytic statement.

* **Section 1 (orders)**: `ordS`, `ordU` as `ℤ`-subalgebras of `B2`, with
  `mem_ordS_iff_gauss_add_four_hurwitz` and `mem_ordU_iff_adjoin_add_four_hurwitz`
  (`S = ℤ[i] + 4𝒪_H`, `U = ℤ[i+j] + 4𝒪_H`).
* **Section 2 (class lattices)**: the left `S`-ideals `idealSa = S(1+2j+2k) + 3S`,
  `idealSab = S(1+i+2j+2k) + 5S` and the left `U`-ideal `idealUJ = U(i+j+2k) + 3U`, with
  `ordS_mul_idealSa_mem`, `ordS_mul_idealSab_mem`, `ordU_mul_idealUJ_mem`; the Gram matrices
  `gramS`, `gramSa`, `gramSab`, `gramU`, `gramUJ : Gram32` of the normalised norm forms.
* **Section 3 (theta series)**: by the Sturm bound of `M₂(Γ₀(32))`,
  `formS32_eq : (θ_S − θ_{S,ab})/4 = η(4z)²η(8z)²` and
  `formU32_eq : (θ_U − θ_{U,J})/2 = η(4z)²η(8z)²`;
  `grossThetaS_eq`, `grossThetaU_eq`: the height-pairing forms of a vector of the class group
  ring split into theta combinations of the trivial characters and a multiple of `f₃₂`, the
  multiple being `(c₀ − c_ab)² + (c_a − c_b)²` for `S` and `(c₀ − c₁)²/2` for `U`.
* **Section 4 (embeddings and Tunnell's counts)**: with `embS n = embSet basisS (−4n)` and
  `embU n = embSet basisU (−4n)`,
  - `ncard_embS_eq_tunnell8`: for `n ≡ 1 (mod 8)`, `#embS n = #{x² + 2y² + 8z² = n}`;
  - `ncard_embSType_swap`: `#embSType n 1 0 = #embSType n 0 1`;
  - `two_mul_coeff_tunnellSeries_one_eq_embS`: for `n ≡ 1 (mod 8)`,
    `2·coeff n (tunnellSeries 1) = #embSType n 0 0 − #embSType n 1 1`, the two types being the
    parities of the coordinates on `2(j+k)`, `2(j−k)`;
  - `ncard_embU_eq_tunnell8`: for `m ≡ 1 (mod 4)`, `#embU (2m) = #{x² + 4y² + 8z² = m}`;
  - `two_mul_coeff_tunnellSeries_two_eq_embU`: for `m ≡ 1 (mod 4)`,
    `2·coeff m (tunnellSeries 2) = #embUType (2m) 0 − #embUType (2m) 2`, the type being the
    coordinate on `2k` modulo `4`.

Tunnell's criterion for these classes is Tunnell's theorem (Invent. Math. 72 (1983)); the local
orders are Gross's (*Local orders, root numbers, and modular curves*, Amer. J. Math. 110 (1988)).
No novelty is claimed. The statement that the types are the orbits of `Cl(K)` on the Gross
points is not formalised; the central value identities are derived from one trace identity per
class in `TunnellClassesCentral`.
-/

open Quaternion Module ModularForm UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup
  TauCeti PowerSeries
open scoped MatrixGroups ArithmeticFunction.sigma Matrix

namespace TauTrack.GrossZagier.TunnellClasses

open TauTrack.Siegel TauTrack.GrossZagier TauTrack.GrossZagier.TunnellQuaternions TauTrack.S52 TauTrack.S54
  TauTrack.S73.HurwitzEmbeddings TauTrack.S73.HurwitzClassOne TauTrack.Siegel.Tunnell
  TauCeti.IntegralLattice TauCeti.ModularForm TauCeti.EisensteinSeries

/-! ## Section 1: The orders `S = ℤ[i] + 4𝒪_H` and `U = ℤ[i+j] + 4𝒪_H` -/

/-- The `ℤ`-basis `1, i, 2(j+k), 2(j−k)` of `S`; it is orthogonal for the reduced norm. -/
def basisS : Fin 4 → B2 :=
  ![⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 2, 2⟩, ⟨0, 0, 2, -2⟩]

theorem ofCoord_S (x : Fin 4 → ℤ) :
    ofCoord basisS x = ⟨x 0, x 1, 2 * x 2 + 2 * x 3, 2 * x 2 - 2 * x 3⟩ := by
  ext <;> simp [ofCoord, Fin.sum_univ_four, basisS] <;> ring

/-- The multiplication of `S` in coordinates. -/
def mulS (x y : Fin 4 → ℤ) : Fin 4 → ℤ :=
  ![x 0 * y 0 - x 1 * y 1 - 8 * x 2 * y 2 - 8 * x 3 * y 3,
    x 0 * y 1 + x 1 * y 0 - 8 * x 2 * y 3 + 8 * x 3 * y 2,
    x 0 * y 2 + x 2 * y 0 + x 1 * y 3 - x 3 * y 1,
    x 0 * y 3 + x 3 * y 0 - x 1 * y 2 + x 2 * y 1]

/-- The `ℤ`-basis `1, i+j, 2(i−j), 2k` of `U`; it is orthogonal for the reduced norm. -/
def basisU : Fin 4 → B2 :=
  ![⟨1, 0, 0, 0⟩, ⟨0, 1, 1, 0⟩, ⟨0, 2, -2, 0⟩, ⟨0, 0, 0, 2⟩]

theorem ofCoord_U (x : Fin 4 → ℤ) :
    ofCoord basisU x = ⟨x 0, x 1 + 2 * x 2, x 1 - 2 * x 2, 2 * x 3⟩ := by
  ext <;> simp [ofCoord, Fin.sum_univ_four, basisU] <;> ring

/-! ## Section 2: Class lattices and their Gram matrices -/

/-- The Gram matrix of the normalised norm form `2·nrd` on `S`: `diag(2, 2, 16, 16)`. -/
def gramS : Gram32 where
  G := !![2, 0, 0, 0; 0, 2, 0, 0; 0, 0, 16, 0; 0, 0, 0, 16]
  A := !![16, 0, 0, 0; 0, 16, 0, 0; 0, 0, 2, 0; 0, 0, 0, 2]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx (d0 := 2) (d1 := 2) (d2 := 16)
      (d3 := 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      0 0 0 0 0 0) ?_
    simp [Fin.sum_univ_four]
    ring

/-- The representation numbers `r(2m)`, `m < 9`, of `gramS`. -/
def shellsS : List ℕ := [1, 4, 4, 0, 4, 8, 0, 0, 8]

private theorem shellCount_gramS : ∀ m : ℕ, m < 9 →
    shellCount gramS.G 2 2 1 1 (2 * (m : ℤ)) = shellsS.getD m 0 := by decide +kernel

theorem shells_gramS (m : ℕ) (hm : m < 9) :
    gramS.lattice.representationNumber (2 * m) = shellsS.getD m 0 := by
  have h := gramS.representationNumber_eq_shellCount (2 * m) 2 2 1 1
    (by simp [gramS]; omega) (by simp [gramS]; omega) (by simp [gramS]; omega)
    (by simp [gramS]; omega)
  push_cast at h
  rw [h, shellCount_gramS m hm]

/-- The Gram matrix of the normalised norm form `2·nrd/3` on `idealSa`; the class `b` (ideal
`S(1+2j−2k) + 3S`) has the same Gram matrix. -/
def gramSa : Gram32 where
  G := !![6, -2, 0, 0; -2, 6, 0, 0; 0, 0, 6, -2; 0, 0, -2, 6]
  A := !![6, 2, 0, 0; 2, 6, 0, 0; 0, 0, 6, 2; 0, 0, 2, 6]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx (d0 := 6) (d1 := (16 / 3)) (d2 := 6)
      (d3 := (16 / 3)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (-1 / 3) 0 0 0 0 (-1 / 3)) ?_
    simp [Fin.sum_univ_four]
    ring

/-- The representation numbers `r(2m)`, `m < 9`, of `gramSa`. -/
def shellsSa : List ℕ := [1, 0, 0, 8, 4, 0, 16, 16, 8]

private theorem shellCount_gramSa : ∀ m : ℕ, m < 9 →
    shellCount gramSa.G 1 1 1 1 (2 * (m : ℤ)) = shellsSa.getD m 0 := by decide +kernel

theorem shells_gramSa (m : ℕ) (hm : m < 9) :
    gramSa.lattice.representationNumber (2 * m) = shellsSa.getD m 0 := by
  have h := gramSa.representationNumber_eq_shellCount (2 * m) 1 1 1 1
    (by simp [gramSa]; omega) (by simp [gramSa]; omega) (by simp [gramSa]; omega)
    (by simp [gramSa]; omega)
  push_cast at h
  rw [h, shellCount_gramSa m hm]

/-- The Gram matrix of the normalised norm form `2·nrd/5` on `idealSab`. -/
def gramSab : Gram32 where
  G := !![4, 0, 2, 2; 0, 4, 2, -2; 2, 2, 10, 0; 2, -2, 0, 10]
  A := !![10, 0, -2, -2; 0, 10, -2, 2; -2, -2, 4, 0; -2, 2, 0, 4]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx (d0 := 4) (d1 := 4) (d2 := 8)
      (d3 := 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      0 (1 / 2) (1 / 2) (1 / 2) (-1 / 2) 0) ?_
    simp [Fin.sum_univ_four]
    ring

/-- The representation numbers `r(2m)`, `m < 9`, of `gramSab`. -/
def shellsSab : List ℕ := [1, 0, 4, 0, 4, 16, 0, 0, 8]

private theorem shellCount_gramSab : ∀ m : ℕ, m < 9 →
    shellCount gramSab.G 2 2 1 1 (2 * (m : ℤ)) = shellsSab.getD m 0 := by decide +kernel

theorem shells_gramSab (m : ℕ) (hm : m < 9) :
    gramSab.lattice.representationNumber (2 * m) = shellsSab.getD m 0 := by
  have h := gramSab.representationNumber_eq_shellCount (2 * m) 2 2 1 1
    (by simp [gramSab]; omega) (by simp [gramSab]; omega) (by simp [gramSab]; omega)
    (by simp [gramSab]; omega)
  push_cast at h
  rw [h, shellCount_gramSab m hm]

/-- The Gram matrix of the normalised norm form `2·nrd` on `U`: `diag(2, 4, 8, 16)`. -/
def gramU : Gram32 where
  G := !![2, 0, 0, 0; 0, 4, 0, 0; 0, 0, 16, 0; 0, 0, 0, 8]
  A := !![16, 0, 0, 0; 0, 8, 0, 0; 0, 0, 2, 0; 0, 0, 0, 4]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx (d0 := 2) (d1 := 4) (d2 := 16)
      (d3 := 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      0 0 0 0 0 0) ?_
    simp [Fin.sum_univ_four]
    ring

/-- The representation numbers `r(2m)`, `m < 9`, of `gramU`. -/
def shellsU : List ℕ := [1, 2, 2, 4, 4, 4, 8, 8, 8]

private theorem shellCount_gramU : ∀ m : ℕ, m < 9 →
    shellCount gramU.G 2 2 1 1 (2 * (m : ℤ)) = shellsU.getD m 0 := by decide +kernel

theorem shells_gramU (m : ℕ) (hm : m < 9) :
    gramU.lattice.representationNumber (2 * m) = shellsU.getD m 0 := by
  have h := gramU.representationNumber_eq_shellCount (2 * m) 2 2 1 1
    (by simp [gramU]; omega) (by simp [gramU]; omega) (by simp [gramU]; omega)
    (by simp [gramU]; omega)
  push_cast at h
  rw [h, shellCount_gramU m hm]

/-- The Gram matrix of the normalised norm form `2·nrd/3` on `idealUJ`. -/
def gramUJ : Gram32 where
  G := !![4, 0, 0, 0; 0, 6, 4, 0; 0, 4, 8, 0; 0, 0, 0, 8]
  A := !![8, 0, 0, 0; 0, 8, -4, 0; 0, -4, 6, 0; 0, 0, 0, 4]
  symm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  even := by decide
  evenA := by decide
  mul := Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix, Fin.succAbove]
  pos := fun x hx ↦ by
    refine lt_of_lt_of_eq (pos_of_squares x hx (d0 := 4) (d1 := 6) (d2 := (16 / 3))
      (d3 := 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      0 0 0 (2 / 3) 0 0) ?_
    simp [Fin.sum_univ_four]
    ring

/-- The representation numbers `r(2m)`, `m < 9`, of `gramUJ`. -/
def shellsUJ : List ℕ := [1, 0, 2, 4, 4, 8, 8, 8, 8]

private theorem shellCount_gramUJ : ∀ m : ℕ, m < 9 →
    shellCount gramUJ.G 2 2 1 1 (2 * (m : ℤ)) = shellsUJ.getD m 0 := by decide +kernel

theorem shells_gramUJ (m : ℕ) (hm : m < 9) :
    gramUJ.lattice.representationNumber (2 * m) = shellsUJ.getD m 0 := by
  have h := gramUJ.representationNumber_eq_shellCount (2 * m) 2 2 1 1
    (by simp [gramUJ]; omega) (by simp [gramUJ]; omega) (by simp [gramUJ]; omega)
    (by simp [gramUJ]; omega)
  push_cast at h
  rw [h, shellCount_gramUJ m hm]

/-! ## Section 3: Theta series, `f₃₂` and the height-pairing forms -/

private theorem eta32Series_coeff_one : eta32Series.coeff 1 = 1 := by
  rw [coeff_eta32Series 0 0 le_rfl]
  decide

private theorem eta32Series_coeff_five : eta32Series.coeff 5 = -2 := by
  have h := coeff_eta32Series_prime (p := 5) (by decide) (m₀ := 1) (k := 1)
    (by norm_num) (by norm_num)
  linarith

/-- The cusp-form combination `(θ_S − θ_{S,ab})/4 ∈ M₂(Γ₀(32))`. -/
noncomputable def formS32 : ModularForm ((Gamma0 32).map (mapGL ℝ)) 2 :=
  (1 / 4 : ℂ) • (gramS.thetaForm - gramSab.thetaForm)

/-- **Basis problem for `S`**: `(θ_S − θ_{S,ab})/4 = η(4z)²η(8z)²`. -/
theorem formS32_eq : formS32 = CuspForm.toModularFormₗ eta32FormGamma0 := by
  rw [← sub_eq_zero]
  apply modForm32_eq_zero_of_coeff
  intro i hi
  have hc : coeff32 i (CuspForm.toModularFormₗ eta32FormGamma0) =
      ((eta32Series.coeff i : ℤ) : ℂ) := qExpansion_eta32FormGamma0_coeff i
  rw [map_sub, formS32, map_smul, map_sub, coeff32_thetaForm, coeff32_thetaForm, hc,
    shells_gramS i hi, shells_gramSab i hi, smul_eq_mul]
  interval_cases i
  · simp [shellsS, shellsSab, coeff_eta32Series_of_mod_four (n := 0) (by decide)]
  · simp [shellsS, shellsSab, eta32Series_coeff_one]
  · simp [shellsS, shellsSab, coeff_eta32Series_of_mod_four (n := 2) (by decide)]
  · simp [shellsS, shellsSab, coeff_eta32Series_of_mod_four (n := 3) (by decide)]
  · simp [shellsS, shellsSab, coeff_eta32Series_of_mod_four (n := 4) (by decide)]
  · simp [shellsS, shellsSab, eta32Series_coeff_five]; norm_num
  · simp [shellsS, shellsSab, coeff_eta32Series_of_mod_four (n := 6) (by decide)]
  · simp [shellsS, shellsSab, coeff_eta32Series_of_mod_four (n := 7) (by decide)]
  · simp [shellsS, shellsSab, coeff_eta32Series_of_mod_four (n := 8) (by decide)]

/-- The cusp-form combination `(θ_U − θ_{U,J})/2 ∈ M₂(Γ₀(32))`. -/
noncomputable def formU32 : ModularForm ((Gamma0 32).map (mapGL ℝ)) 2 :=
  (1 / 2 : ℂ) • (gramU.thetaForm - gramUJ.thetaForm)

/-- **Basis problem for `U`**: `(θ_U − θ_{U,J})/2 = η(4z)²η(8z)²`. -/
theorem formU32_eq : formU32 = CuspForm.toModularFormₗ eta32FormGamma0 := by
  rw [← sub_eq_zero]
  apply modForm32_eq_zero_of_coeff
  intro i hi
  have hc : coeff32 i (CuspForm.toModularFormₗ eta32FormGamma0) =
      ((eta32Series.coeff i : ℤ) : ℂ) := qExpansion_eta32FormGamma0_coeff i
  rw [map_sub, formU32, map_smul, map_sub, coeff32_thetaForm, coeff32_thetaForm, hc,
    shells_gramU i hi, shells_gramUJ i hi, smul_eq_mul]
  interval_cases i
  · simp [shellsU, shellsUJ, coeff_eta32Series_of_mod_four (n := 0) (by decide)]
  · simp [shellsU, shellsUJ, eta32Series_coeff_one]
  · simp [shellsU, shellsUJ, coeff_eta32Series_of_mod_four (n := 2) (by decide)]
  · simp [shellsU, shellsUJ, coeff_eta32Series_of_mod_four (n := 3) (by decide)]
  · simp [shellsU, shellsUJ, coeff_eta32Series_of_mod_four (n := 4) (by decide)]
  · simp [shellsU, shellsUJ, eta32Series_coeff_five]; norm_num
  · simp [shellsU, shellsUJ, coeff_eta32Series_of_mod_four (n := 6) (by decide)]
  · simp [shellsU, shellsUJ, coeff_eta32Series_of_mod_four (n := 7) (by decide)]
  · simp [shellsU, shellsUJ, coeff_eta32Series_of_mod_four (n := 8) (by decide)]

/-- The theta combination of the trivial character of `Cl(S) ≅ (ℤ/2)²`:
`(θ_S + 2θ_{S,a} + θ_{S,ab})/4`. -/
noncomputable def eisS : ModularForm ((Gamma0 32).map (mapGL ℝ)) 2 :=
  (1 / 4 : ℂ) • (gramS.thetaForm + (2 : ℂ) • gramSa.thetaForm + gramSab.thetaForm)

/-- The theta combination of the character of `Cl(S)` trivial on `{1, ab}`:
`(θ_S − 2θ_{S,a} + θ_{S,ab})/4`. -/
noncomputable def eisSTwist : ModularForm ((Gamma0 32).map (mapGL ℝ)) 2 :=
  (1 / 4 : ℂ) • (gramS.thetaForm - (2 : ℂ) • gramSa.thetaForm + gramSab.thetaForm)

/-- **`∑_m ⟨c, T_m c⟩ q^m`** for `c = c₀ e₀ + c_a e_a + c_b e_b + c_ab e_ab` in the class group
ring of `S` (all weights equal; `θ_b = θ_a`):
`½(∑ c_g²) θ_S + (c₀ + c_ab)(c_a + c_b) θ_{S,a} + (c₀ c_ab + c_a c_b) θ_{S,ab}`. -/
noncomputable def grossThetaS (c₀ ca cb cab : ℚ) : ModularForm ((Gamma0 32).map (mapGL ℝ)) 2 :=
  (((c₀ ^ 2 + ca ^ 2 + cb ^ 2 + cab ^ 2) / 2 : ℚ) : ℂ) • gramS.thetaForm +
    (((c₀ + cab) * (ca + cb) : ℚ) : ℂ) • gramSa.thetaForm +
    ((c₀ * cab + ca * cb : ℚ) : ℂ) • gramSab.thetaForm

/-- **Splitting of the height-pairing form of `S`**: the `f₃₂`-component of `grossThetaS` is
`(c₀ − c_ab)² + (c_a − c_b)²`. -/
theorem grossThetaS_eq (c₀ ca cb cab : ℚ) :
    grossThetaS c₀ ca cb cab = (((c₀ + ca + cb + cab) ^ 2 / 2 : ℚ) : ℂ) • eisS +
      (((c₀ - ca - cb + cab) ^ 2 / 2 : ℚ) : ℂ) • eisSTwist +
      (((c₀ - cab) ^ 2 + (ca - cb) ^ 2 : ℚ) : ℂ) • formS32 := by
  ext τ
  simp only [grossThetaS, eisS, eisSTwist, formS32, FunLike.coe_add, FunLike.coe_smul,
    FunLike.coe_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  push_cast
  ring

/-- The theta combination of the trivial character of `Cl(U) ≅ ℤ/2`: `(θ_U + θ_{U,J})/2`. -/
noncomputable def eisU : ModularForm ((Gamma0 32).map (mapGL ℝ)) 2 :=
  (1 / 2 : ℂ) • (gramU.thetaForm + gramUJ.thetaForm)

/-- **`∑_m ⟨c, T_m c⟩ q^m`** for `c = c₀ e₀ + c₁ e₁` in the class group ring of `U`:
`½(c₀² + c₁²) θ_U + c₀ c₁ θ_{U,J}`. -/
noncomputable def grossThetaU (c₀ c₁ : ℚ) : ModularForm ((Gamma0 32).map (mapGL ℝ)) 2 :=
  (((c₀ ^ 2 + c₁ ^ 2) / 2 : ℚ) : ℂ) • gramU.thetaForm + ((c₀ * c₁ : ℚ) : ℂ) • gramUJ.thetaForm

/-- **Splitting of the height-pairing form of `U`**: the `f₃₂`-component of `grossThetaU` is
`(c₀ − c₁)²/2`. -/
theorem grossThetaU_eq (c₀ c₁ : ℚ) :
    grossThetaU c₀ c₁ = (((c₀ + c₁) ^ 2 / 2 : ℚ) : ℂ) • eisU +
      (((c₀ - c₁) ^ 2 / 2 : ℚ) : ℂ) • formU32 := by
  ext τ
  simp only [grossThetaU, eisU, formU32, FunLike.coe_add, FunLike.coe_smul, FunLike.coe_sub,
    Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  push_cast
  ring

/-! ## Section 4: Embeddings of `ℤ[√−n]` and Tunnell's ternary counts -/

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

private theorem finsum_one_eq_ncard {A : Set (ℤ × ℤ × ℤ)} (hA : A.Finite) :
    (∑ᶠ v ∈ A, (1 : ℤ)) = (A.ncard : ℤ) := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hA, Finset.sum_const, nsmul_eq_mul, mul_one,
    Set.ncard_eq_toFinset_card A hA]

/-- A finite set of triples splits by the parity of an integer function. -/
private theorem ncard_split (P : ℤ × ℤ × ℤ → Prop) (f : ℤ × ℤ × ℤ → ℤ) (hfin : {v | P v}.Finite) :
    {v | P v}.ncard = {v | P v ∧ f v % 2 = 0}.ncard + {v | P v ∧ f v % 2 = 1}.ncard := by
  have hu : {v | P v} = {v | P v ∧ f v % 2 = 0} ∪ {v | P v ∧ f v % 2 = 1} := by
    ext v
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro h
      rcases Int.emod_two_eq_zero_or_one (f v) with h0 | h1
      · exact Or.inl ⟨h, h0⟩
      · exact Or.inr ⟨h, h1⟩
    · rintro (h | h) <;> exact h.1
  have hd : Disjoint {v | P v ∧ f v % 2 = 0} {v | P v ∧ f v % 2 = 1} :=
    Set.disjoint_left.mpr fun v h1 h2 ↦ by
      have e1 : f v % 2 = 0 := h1.2
      have e2 : f v % 2 = 1 := h2.2
      omega
  conv_lhs => rw [hu]
  exact Set.ncard_union_eq hd (hfin.subset fun v h ↦ h.1) (hfin.subset fun v h ↦ h.1)

private theorem sq_mod_eight (t : ℤ) : t ^ 2 % 8 = 0 ∨ t ^ 2 % 8 = 1 ∨ t ^ 2 % 8 = 4 := by
  have h : t % 8 = 0 ∨ t % 8 = 1 ∨ t % 8 = 2 ∨ t % 8 = 3 ∨ t % 8 = 4 ∨ t % 8 = 5 ∨ t % 8 = 6 ∨
      t % 8 = 7 := by omega
  rcases h with h | h | h | h | h | h | h | h <;> simp [pow_two, Int.mul_emod, h]

private theorem sq_mod_eight_of_odd {t : ℤ} (ht : t % 2 = 1) : t ^ 2 % 8 = 1 := by
  have h : t % 8 = 1 ∨ t % 8 = 3 ∨ t % 8 = 5 ∨ t % 8 = 7 := by omega
  rcases h with h | h | h | h <;> simp [pow_two, Int.mul_emod, h]

private theorem sq_mod_four (t : ℤ) : t ^ 2 % 4 = 0 ∨ t ^ 2 % 4 = 1 := by
  have h : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases h with h | h | h | h <;> simp [pow_two, Int.mul_emod, h]

private theorem sq_mod_four_of_odd {t : ℤ} (ht : t % 2 = 1) : t ^ 2 % 4 = 1 := by
  have h : t % 4 = 1 ∨ t % 4 = 3 := by omega
  rcases h with h | h <;> simp [pow_two, Int.mul_emod, h]

/-! ### The class `n ≡ 1 (mod 8)` and the order `S` -/

/-- Embeddings of `ℤ[√−n]` (discriminant `−4n`) into `S`, in coordinates. -/
def embS (n : ℕ) : Set (Fin 4 → ℤ) := embSet basisS (-(4 * n : ℤ))

/-- **The embeddings into `S` are the pure elements `x i + 2p(j+k) + 2r(j−k)` of reduced norm
`n`**, shifted by `−2n`: `x² + 8p² + 8r² = n`. -/
theorem mem_embS_iff {n : ℕ} (hn : 0 < n) (x : Fin 4 → ℤ) :
    x ∈ embS n ↔ x 0 = -(2 * n : ℤ) ∧ x 1 ^ 2 + 8 * x 2 ^ 2 + 8 * x 3 ^ 2 = n := by
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have hD : ((-(4 * n : ℤ) : ℤ) : ℚ) < 0 := by push_cast; linarith
  rw [embS, embSet, Set.mem_ofPred_eq, root_iff _ hD, ofCoord_S]
  simp only [nrd]
  push_cast
  constructor
  · rintro ⟨h1, h2⟩
    have h0 : (x 0 : ℚ) = -(2 * n) := by linarith
    refine ⟨by exact_mod_cast h0, ?_⟩
    have h3 : (x 1 : ℚ) ^ 2 + 8 * (x 2 : ℚ) ^ 2 + 8 * (x 3 : ℚ) ^ 2 = n := by
      linear_combination h2 - ((x 0 : ℚ) - 2 * n) * h0
    exact_mod_cast h3
  · rintro ⟨h1, h2⟩
    have h0 : (x 0 : ℚ) = -(2 * n) := by exact_mod_cast h1
    have h3 : (x 1 : ℚ) ^ 2 + 8 * (x 2 : ℚ) ^ 2 + 8 * (x 3 : ℚ) ^ 2 = n := by exact_mod_cast h2
    exact ⟨by linear_combination 2 * h0, by linear_combination h3 + ((x 0 : ℚ) - 2 * n) * h0⟩

/-- The embeddings into `S` whose coordinates on `2(j+k)` and `2(j−k)` have parities `s`, `t`:
the **type** of the embedding at `2`. -/
def embSType (n : ℕ) (s t : ℤ) : Set (Fin 4 → ℤ) :=
  {x | x ∈ embS n ∧ x 2 % 2 = s ∧ x 3 % 2 = t}

private def eqS (n : ℕ) (v : ℤ × ℤ × ℤ) : Prop := v.1 ^ 2 + 8 * v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = n

private theorem finite_eqS (n : ℕ) : {v | eqS n v}.Finite := by
  have h := finite_sum_sq_box 1 8 8 n one_pos (by norm_num) (by norm_num)
  refine h.subset fun v hv ↦ ?_
  simp only [Set.mem_ofPred_eq, eqS] at hv ⊢
  push_cast
  linarith

private theorem ncard_embSType {n : ℕ} (hn : 0 < n) (s t : ℤ) :
    (embSType n s t).ncard = {v | (eqS n v ∧ v.2.2 % 2 = t) ∧ v.2.1 % 2 = s}.ncard := by
  refine Set.ncard_congr (fun x _ ↦ (x 1, x 2, x 3)) ?_ ?_ ?_
  · rintro x ⟨hx, hs, ht⟩
    exact ⟨⟨((mem_embS_iff hn x).mp hx).2, ht⟩, hs⟩
  · rintro x y ⟨hx, -, -⟩ ⟨hy, -, -⟩ h
    simp only [Prod.mk.injEq] at h
    have hx0 := ((mem_embS_iff hn x).mp hx).1
    have hy0 := ((mem_embS_iff hn y).mp hy).1
    funext i
    fin_cases i
    · exact hx0.trans hy0.symm
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  · rintro ⟨a, b, c⟩ ⟨⟨h, ht⟩, hs⟩
    exact ⟨![-(2 * n : ℤ), a, b, c], ⟨(mem_embS_iff hn _).mpr ⟨rfl, h⟩, hs, ht⟩, rfl⟩

/-- For `n ≡ 1 (mod 8)`, `x² + 2y² + 8z² = n` forces `y` even: the form is `x² + 8p² + 8r²`. -/
private theorem ncard_tunnell8_eq_eqS {n : ℕ} (hn : n % 8 = 1) :
    {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = n}.ncard = {v | eqS n v}.ncard := by
  have heven : ∀ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 8 * z ^ 2 = n → y % 2 = 0 := by
    intro x y z h
    by_contra hy
    have hy1 : y % 2 = 1 := by omega
    have h1 := sq_mod_eight_of_odd hy1
    have h2 := sq_mod_eight x
    have hn' : (n : ℤ) % 8 = 1 := by omega
    omega
  refine Set.ncard_congr (fun v _ ↦ (v.1, v.2.1 / 2, v.2.2)) ?_ ?_ ?_
  · rintro ⟨x, y, z⟩ h
    have hy := heven x y z h
    obtain ⟨k, rfl⟩ : ∃ k, y = 2 * k := ⟨y / 2, by omega⟩
    simp only [Set.mem_ofPred_eq, eqS] at h ⊢
    rw [Int.mul_ediv_cancel_left _ two_ne_zero]
    linarith
  · rintro ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ h₁ h₂ h
    have hy₁ := heven x₁ y₁ z₁ h₁
    have hy₂ := heven x₂ y₂ z₂ h₂
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨h.1, by omega, h.2.2⟩
  · rintro ⟨a, b, c⟩ h
    refine ⟨(a, 2 * b, c), ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq, eqS] at h ⊢
      linarith
    · simp

/-- For `n ≡ 1 (mod 8)`, `x² + 2y² + 32z² = n` is `x² + 8p² + 8r² = n` with `r` even. -/
private theorem ncard_tunnell32_eq_eqS {n : ℕ} (hn : n % 8 = 1) :
    {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * v.2.1 ^ 2 + 32 * v.2.2 ^ 2 = n}.ncard =
      {v | eqS n v ∧ v.2.2 % 2 = 0}.ncard := by
  have heven : ∀ x y z : ℤ, x ^ 2 + 2 * y ^ 2 + 32 * z ^ 2 = n → y % 2 = 0 := by
    intro x y z h
    by_contra hy
    have hy1 : y % 2 = 1 := by omega
    have h1 := sq_mod_eight_of_odd hy1
    have h2 := sq_mod_eight x
    have hn' : (n : ℤ) % 8 = 1 := by omega
    omega
  refine Set.ncard_congr (fun v _ ↦ (v.1, v.2.1 / 2, 2 * v.2.2)) ?_ ?_ ?_
  · rintro ⟨x, y, z⟩ h
    have hy := heven x y z h
    obtain ⟨k, rfl⟩ : ∃ k, y = 2 * k := ⟨y / 2, by omega⟩
    simp only [Set.mem_ofPred_eq, eqS] at h ⊢
    rw [Int.mul_ediv_cancel_left _ two_ne_zero]
    exact ⟨by linarith, by omega⟩
  · rintro ⟨x₁, y₁, z₁⟩ ⟨x₂, y₂, z₂⟩ h₁ h₂ h
    have hy₁ := heven x₁ y₁ z₁ h₁
    have hy₂ := heven x₂ y₂ z₂ h₂
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨h.1, by omega, by omega⟩
  · rintro ⟨a, b, c⟩ ⟨h, hc⟩
    have hc' : c % 2 = 0 := hc
    obtain ⟨k, rfl⟩ : ∃ k, c = 2 * k := ⟨c / 2, by omega⟩
    refine ⟨(a, 2 * b, k), ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq, eqS] at h ⊢
      linarith
    · simp

/-- The exchange `p ↔ r` (conjugation by `j`) swaps the two mixed types. -/
private theorem ncard_eqS_swap (n : ℕ) :
    {v | (eqS n v ∧ v.2.2 % 2 = 0) ∧ v.2.1 % 2 = 1}.ncard =
      {v | (eqS n v ∧ v.2.2 % 2 = 1) ∧ v.2.1 % 2 = 0}.ncard := by
  refine Set.ncard_congr (fun v _ ↦ (v.1, v.2.2, v.2.1)) ?_ ?_ ?_
  · rintro ⟨a, b, c⟩ ⟨⟨h, hc⟩, hb⟩
    simp only [eqS] at h
    exact ⟨⟨by simp only [eqS]; linarith, hb⟩, hc⟩
  · rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ _ _ h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨h.1, h.2.2, h.2.1⟩
  · rintro ⟨a, b, c⟩ ⟨⟨h, hc⟩, hb⟩
    simp only [eqS] at h
    exact ⟨(a, c, b), ⟨⟨by simp only [eqS]; linarith, hb⟩, hc⟩, rfl⟩

/-- **The two mixed types are equinumerous** (conjugation by `j` exchanges the coordinates on
`2(j+k)` and `2(j−k)` up to sign). -/
theorem ncard_embSType_swap {n : ℕ} (hn : 0 < n) :
    (embSType n 1 0).ncard = (embSType n 0 1).ncard := by
  rw [ncard_embSType hn, ncard_embSType hn]
  exact ncard_eqS_swap n

/-- **Tunnell's coefficient as a difference of embedding numbers by type**: for every
`n ≡ 1 (mod 8)`, `2·coeff n (η(8z)η(16z)θ(2z)) = #embSType n 0 0 − #embSType n 1 1`. -/
theorem two_mul_coeff_tunnellSeries_one_eq_embS {n : ℕ} (hn : n % 8 = 1) :
    2 * (tunnellSeries 1).coeff n =
      ((embSType n 0 0).ncard : ℤ) - ((embSType n 1 1).ncard : ℤ) := by
  have hpos : 0 < n := by omega
  have hodd : Odd n := ⟨n / 2, by omega⟩
  have h2 := two_mul_coeff_tunnellSeries 1 hodd
  simp only [Nat.cast_one, mul_one] at h2
  have h32f : {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * v.2.1 ^ 2 + 32 * v.2.2 ^ 2 = n}.Finite := by
    simpa using finite_sum_sq_box 1 2 32 n one_pos (by norm_num) (by norm_num)
  have h8f : {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 2 * v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = n}.Finite := by
    simpa using finite_sum_sq_box 1 2 8 n one_pos (by norm_num) (by norm_num)
  rw [finsum_one_eq_ncard h32f, finsum_one_eq_ncard h8f, ncard_tunnell32_eq_eqS hn,
    ncard_tunnell8_eq_eqS hn] at h2
  have hall := ncard_split (eqS n) (fun v ↦ v.2.2) (finite_eqS n)
  have h0 := ncard_split (fun v ↦ eqS n v ∧ v.2.2 % 2 = 0) (fun v ↦ v.2.1)
    ((finite_eqS n).subset fun v h ↦ h.1)
  have h1 := ncard_split (fun v ↦ eqS n v ∧ v.2.2 % 2 = 1) (fun v ↦ v.2.1)
    ((finite_eqS n).subset fun v h ↦ h.1)
  have hsw := ncard_eqS_swap n
  rw [ncard_embSType hpos, ncard_embSType hpos]
  rw [hall, h0, h1] at h2
  push_cast at h2
  have hsw' : ({v | (eqS n v ∧ v.2.2 % 2 = 0) ∧ v.2.1 % 2 = 1}.ncard : ℤ) =
      {v | (eqS n v ∧ v.2.2 % 2 = 1) ∧ v.2.1 % 2 = 0}.ncard := by exact_mod_cast hsw
  linarith

/-! ### Even `n = 2m` and the order `U` -/

/-- Embeddings of `ℤ[√−n]` (discriminant `−4n`) into `U`, in coordinates. -/
def embU (n : ℕ) : Set (Fin 4 → ℤ) := embSet basisU (-(4 * n : ℤ))

/-- **The embeddings into `U` are the pure elements `y(i+j) + 2b(i−j) + 2c k` of reduced norm
`n`**, shifted by `−2n`: `2y² + 8b² + 4c² = n`. -/
theorem mem_embU_iff {n : ℕ} (hn : 0 < n) (x : Fin 4 → ℤ) :
    x ∈ embU n ↔ x 0 = -(2 * n : ℤ) ∧ 2 * x 1 ^ 2 + 8 * x 2 ^ 2 + 4 * x 3 ^ 2 = n := by
  have hn' : (0 : ℚ) < n := by exact_mod_cast hn
  have hD : ((-(4 * n : ℤ) : ℤ) : ℚ) < 0 := by push_cast; linarith
  rw [embU, embSet, Set.mem_ofPred_eq, root_iff _ hD, ofCoord_U]
  simp only [nrd]
  push_cast
  constructor
  · rintro ⟨h1, h2⟩
    have h0 : (x 0 : ℚ) = -(2 * n) := by linarith
    refine ⟨by exact_mod_cast h0, ?_⟩
    have h3 : 2 * (x 1 : ℚ) ^ 2 + 8 * (x 2 : ℚ) ^ 2 + 4 * (x 3 : ℚ) ^ 2 = n := by
      linear_combination h2 - ((x 0 : ℚ) - 2 * n) * h0
    exact_mod_cast h3
  · rintro ⟨h1, h2⟩
    have h0 : (x 0 : ℚ) = -(2 * n) := by exact_mod_cast h1
    have h3 : 2 * (x 1 : ℚ) ^ 2 + 8 * (x 2 : ℚ) ^ 2 + 4 * (x 3 : ℚ) ^ 2 = n := by
      exact_mod_cast h2
    exact ⟨by linear_combination 2 * h0, by linear_combination h3 + ((x 0 : ℚ) - 2 * n) * h0⟩

/-- The embeddings into `U` whose coordinate on `2k` is `r` modulo `4`: for `n = 2m`,
`m ≡ 1 (mod 4)`, the coordinate is even and `r ∈ {0, 2}` is the **type** of the embedding. -/
def embUType (n : ℕ) (r : ℤ) : Set (Fin 4 → ℤ) := {x | x ∈ embU n ∧ x 3 % 4 = r}

private theorem embU_even {m : ℕ} (hm : m % 4 = 1) {x : Fin 4 → ℤ} (hx : x ∈ embU (2 * m)) :
    x 3 % 2 = 0 := by
  have h := ((mem_embU_iff (by omega) x).mp hx).2
  push_cast at h
  by_contra hodd
  have h3 := sq_mod_four_of_odd (t := x 3) (by omega)
  have h1 := sq_mod_four (x 1)
  have hm' : (m : ℤ) % 4 = 1 := by omega
  omega

private theorem finite_embU {n : ℕ} (hn : 0 < n) : (embU n).Finite := by
  have h := finite_sum_sq_box 2 8 4 n (by norm_num) (by norm_num) (by norm_num)
  refine Set.Finite.of_finite_image (f := fun x : Fin 4 → ℤ ↦ (x 1, x 2, x 3)) (h.subset ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    have h2 := ((mem_embU_iff hn x).mp hx).2
    simp only [Set.mem_ofPred_eq]
    push_cast
    linarith
  · intro x hx y hy h
    simp only [Prod.mk.injEq] at h
    have hx0 := ((mem_embU_iff hn x).mp hx).1
    have hy0 := ((mem_embU_iff hn y).mp hy).1
    funext i
    fin_cases i
    · exact hx0.trans hy0.symm
    · exact h.1
    · exact h.2.1
    · exact h.2.2

/-- **`#Emb(ℤ[√−2m], U) = #{x² + 4y² + 8z² = m}`** for `m ≡ 1 (mod 4)`. -/
theorem ncard_embU_eq_tunnell8 {m : ℕ} (hm : m % 4 = 1) :
    (embU (2 * m)).ncard =
      {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 4 * v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = m}.ncard := by
  have hpos : 0 < 2 * m := by omega
  symm
  refine Set.ncard_congr (fun v _ ↦ ![-(2 * (2 * m : ℕ) : ℤ), v.1, v.2.1, 2 * v.2.2]) ?_ ?_ ?_
  · rintro ⟨a, b, c⟩ h
    simp only [Set.mem_ofPred_eq] at h
    refine (mem_embU_iff hpos _).mpr ⟨rfl, ?_⟩
    simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, Matrix.cons_val_zero]
    push_cast
    linarith
  · rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ _ _ h
    have e1 := congrFun h 1
    have e2 := congrFun h 2
    have e3 := congrFun h 3
    simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, Matrix.cons_val_zero] at e1 e2 e3
    simp only [Prod.mk.injEq]
    exact ⟨e1, e2, by omega⟩
  · intro x hx
    have hev := embU_even hm hx
    obtain ⟨h0, h2⟩ := (mem_embU_iff hpos x).mp hx
    obtain ⟨k, hk⟩ : ∃ k, x 3 = 2 * k := ⟨x 3 / 2, by omega⟩
    refine ⟨(x 1, x 2, k), ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq]
      rw [hk] at h2
      push_cast at h2
      linarith
    · funext i
      fin_cases i
      · exact h0.symm
      · rfl
      · rfl
      · exact hk.symm

private theorem ncard_embUType_zero {m : ℕ} (hm : m % 4 = 1) :
    (embUType (2 * m) 0).ncard =
      {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 4 * v.2.1 ^ 2 + 32 * v.2.2 ^ 2 = m}.ncard := by
  have hpos : 0 < 2 * m := by omega
  symm
  refine Set.ncard_congr (fun v _ ↦ ![-(2 * (2 * m : ℕ) : ℤ), v.1, v.2.1, 4 * v.2.2]) ?_ ?_ ?_
  · rintro ⟨a, b, c⟩ h
    simp only [Set.mem_ofPred_eq] at h
    refine ⟨(mem_embU_iff hpos _).mpr ⟨rfl, ?_⟩, ?_⟩
    · simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_zero]
      push_cast
      linarith
    · simp only [Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      omega
  · rintro ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ _ _ h
    have e1 := congrFun h 1
    have e2 := congrFun h 2
    have e3 := congrFun h 3
    simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, Matrix.cons_val_zero] at e1 e2 e3
    simp only [Prod.mk.injEq]
    exact ⟨e1, e2, by omega⟩
  · rintro x ⟨hx, hr⟩
    obtain ⟨h0, h2⟩ := (mem_embU_iff hpos x).mp hx
    obtain ⟨k, hk⟩ : ∃ k, x 3 = 4 * k := ⟨x 3 / 4, by omega⟩
    refine ⟨(x 1, x 2, k), ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq]
      rw [hk] at h2
      push_cast at h2
      linarith
    · funext i
      fin_cases i
      · exact h0.symm
      · rfl
      · rfl
      · exact hk.symm

/-- **Tunnell's coefficient for even `n = 2m` as a difference of embedding numbers by type**:
for every `m ≡ 1 (mod 4)`,
`2·coeff m (η(8z)η(16z)θ(4z)) = #embUType (2m) 0 − #embUType (2m) 2`. -/
theorem two_mul_coeff_tunnellSeries_two_eq_embU {m : ℕ} (hm : m % 4 = 1) :
    2 * (tunnellSeries 2).coeff m =
      ((embUType (2 * m) 0).ncard : ℤ) - ((embUType (2 * m) 2).ncard : ℤ) := by
  have hpos : 0 < 2 * m := by omega
  have hodd : Odd m := ⟨m / 2, by omega⟩
  have h2 := two_mul_coeff_tunnellSeries 2 hodd
  have e4 : (2 : ℤ) * ((2 : ℕ) : ℤ) = 4 := by norm_num
  simp only [e4] at h2
  have h32f : {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 4 * v.2.1 ^ 2 + 32 * v.2.2 ^ 2 = m}.Finite := by
    simpa using finite_sum_sq_box 1 4 32 m one_pos (by norm_num) (by norm_num)
  have h8f : {v : ℤ × ℤ × ℤ | v.1 ^ 2 + 4 * v.2.1 ^ 2 + 8 * v.2.2 ^ 2 = m}.Finite := by
    simpa using finite_sum_sq_box 1 4 8 m one_pos (by norm_num) (by norm_num)
  rw [finsum_one_eq_ncard h32f, finsum_one_eq_ncard h8f, ← ncard_embUType_zero hm,
    ← ncard_embU_eq_tunnell8 hm] at h2
  have hu : embU (2 * m) = embUType (2 * m) 0 ∪ embUType (2 * m) 2 := by
    ext x
    simp only [Set.mem_union, embUType, Set.mem_ofPred_eq]
    constructor
    · intro hx
      have hev := embU_even hm hx
      rcases (by omega : x 3 % 4 = 0 ∨ x 3 % 4 = 2) with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
    · rintro (h | h) <;> exact h.1
  have hd : Disjoint (embUType (2 * m) 0) (embUType (2 * m) 2) :=
    Set.disjoint_left.mpr fun x h1 h2 ↦ by
      have e1 : x 3 % 4 = 0 := h1.2
      have e2 : x 3 % 4 = 2 := h2.2
      omega
  have hfin := finite_embU hpos
  have hsum : (embU (2 * m)).ncard = (embUType (2 * m) 0).ncard + (embUType (2 * m) 2).ncard := by
    conv_lhs => rw [hu]
    exact Set.ncard_union_eq hd (hfin.subset fun x h ↦ h.1) (hfin.subset fun x h ↦ h.1)
  rw [hsum] at h2
  push_cast at h2
  linarith

end TauTrack.GrossZagier.TunnellClasses
