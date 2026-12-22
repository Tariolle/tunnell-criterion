
import TauTrack.GrossZagier.TunnellClassesReduced

set_option maxHeartbeats 1600000


/-!
`GrossTraceLocal` evaluates the local sums `localTraceSum q χ N` of Gross's Proposition 8.3 for a
level `N` prime to the modulus `q` of the character. For Tunnell's classes `n ≡ 1 (mod 8)` and
`n = 2m` the level `32` and the modulus `|D|` share the prime `2`; after the trace over the
`2`-part (`TunnellClassesTwoPart`) the cosets that remain are those of `Γ₀(32 n₀)` in `Γ₀(32)`,
`n₀` the odd part of `|D|`, and for `γ ∈ Γ₀(32)` the matrix `γ⁻¹ mod |D|` is upper triangular
modulo the `2`-part of `|D|`. This file contains the finite character sums that this needs.

* `localF_mul_equiv`: the factorisation of `localF` over a coprime product of moduli (the
  statement of the private lemma of `GrossTraceLocal`, restated).
* `localF_of_apply_one_zero`: `localF` at an upper triangular matrix, for a primitive character
  equal to its inverse: `[q ∣ r]·χ(d)·χ(k)·G(χ)`.
* `localF_mul_of_left_borel`: for a modulus `a·b`, a character `χ₁·χ₂` and a matrix upper
  triangular modulo `a`: `localF` is `[a ∣ r]·χ₁(d)·χ₁(b⁻¹k)·G(χ₁)` times the local sum at `b`.
* `localF_chiD_of_dvd`: the same for `χ_D`, `D = D₂·D_o`, at the reduction of an integral
  matrix whose lower left entry is divisible by `|D₂|`.
* `sum_divisors_localTraceSum_twist`: the genus sum identity of
  `GrossTraceLocal.sum_divisors_localTraceSum_eq_grossTraceInterior` with weights on the
  codivisors and a unit factor on the divisors: the interior term of formula (F) of
  `docs/TUNNELL-CLASSES-1-2.md`.
-/

open Complex Finset
open scoped BigOperators Matrix

namespace TauTrack.GrossZagier.TunnellClasses

open TauTrack.S75.TwistFricke (chiD)
open TauTrack.GrossZagier.RankinSelbergOne (rK)
open TauTrack.GrossZagier.GrossTraceLocal
open TauTrack.GrossZagier.GrossGenus
open TauCeti.Multiquadratic

/-! ## The factorisation of `localF` over coprime moduli -/

section CRT

theorem natCast_mul_inv_zmod_of_coprime {N q : ℕ} (hNq : Nat.Coprime N q) :
    (N : ZMod q) * (N : ZMod q)⁻¹ = 1 :=
  ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime N q).mpr hNq)

theorem vecMul_fin_two_apply {q : ℕ} (r j : ZMod q) (M : Matrix (Fin 2) (Fin 2) (ZMod q)) :
    ![r, j] ᵥ* M = ![r * M 0 0 + j * M 1 0, r * M 0 1 + j * M 1 1] := by
  ext i
  fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

theorem chineseRemainder_fst_eq {q₁ q₂ : ℕ} (h : Nat.Coprime q₁ q₂) (x : ZMod (q₁ * q₂)) :
    (ZMod.chineseRemainder h x).1 = ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) x := by
  simp [ZMod.chineseRemainder, ZMod.castHom_apply, Prod.fst_zmod_cast]

theorem chineseRemainder_snd_eq {q₁ q₂ : ℕ} (h : Nat.Coprime q₁ q₂) (x : ZMod (q₁ * q₂)) :
    (ZMod.chineseRemainder h x).2 = ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) x := by
  simp [ZMod.chineseRemainder, ZMod.castHom_apply, Prod.snd_zmod_cast]

theorem changeLevel_mul_changeLevel_apply_eq {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (hcop : Nat.Coprime q₁ q₂) (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂)
    (x : ZMod (q₁ * q₂)) :
    χ₁.changeLevel (dvd_mul_right q₁ q₂) x * χ₂.changeLevel (dvd_mul_left q₂ q₁) x =
      χ₁ (ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) x) *
        χ₂ (ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) x) := by
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    rw [DirichletCharacter.changeLevel_eq_cast_of_dvd _ (dvd_mul_right q₁ q₂),
      DirichletCharacter.changeLevel_eq_cast_of_dvd _ (dvd_mul_left q₂ q₁),
      ← ZMod.castHom_apply, ← ZMod.castHom_apply]
  · rw [MulChar.map_nonunit _ hx, zero_mul]
    have hpair : ¬ IsUnit (ZMod.chineseRemainder hcop x) := by
      rintro ⟨v, hv⟩
      exact hx ⟨Units.map (ZMod.chineseRemainder hcop).symm.toMonoidHom v, by
        simpa [← hv] using (ZMod.chineseRemainder hcop).symm_apply_apply x⟩
    rw [Prod.isUnit_iff, not_and_or, chineseRemainder_fst_eq hcop,
      chineseRemainder_snd_eq hcop] at hpair
    rcases hpair with h1 | h2
    · rw [MulChar.map_nonunit _ h1, zero_mul]
    · rw [MulChar.map_nonunit _ h2, mul_zero]

/-- The factorisation of `localF` over a coprime product of moduli. -/
theorem localF_mul_equiv {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂] (hcop : Nat.Coprime q₁ q₂)
    {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂}
    (A : Matrix.SpecialLinearGroup (Fin 2) (ZMod (q₁ * q₂))) (r k : ℕ) :
    localF (q₁ * q₂) (χ₁.changeLevel (dvd_mul_right q₁ q₂) * χ₂.changeLevel (dvd_mul_left q₂ q₁))
        A r k =
      localF q₁ χ₁ (sl2ZModMulEquiv hcop A).1 r ((q₂ : ZMod q₁)⁻¹.val * k) *
        localF q₂ χ₂ (sl2ZModMulEquiv hcop A).2 r ((q₁ : ZMod q₂)⁻¹.val * k) := by
  let cast₁ := ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁)
  let cast₂ := ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂)
  let u₂ : (ZMod q₁)ˣ := ZMod.unitOfCoprime q₂ hcop.symm
  let u₁ : (ZMod q₂)ˣ := ZMod.unitOfCoprime q₁ hcop
  have hu₂ : (u₂ : ZMod q₁) = (q₂ : ZMod q₁) := ZMod.coe_unitOfCoprime q₂ hcop.symm
  have hu₁ : (u₁ : ZMod q₂) = (q₁ : ZMod q₂) := ZMod.coe_unitOfCoprime q₁ hcop
  let f : ZMod q₁ × ZMod q₂ ≃ ZMod (q₁ * q₂) := (ZMod.chineseRemainder hcop).symm.toEquiv
  have hf_fst : ∀ p : ZMod q₁ × ZMod q₂, cast₁ (f p) = p.1 := fun p ↦ by
    rw [← chineseRemainder_fst_eq hcop]
    exact congrArg Prod.fst ((ZMod.chineseRemainder hcop).apply_symm_apply p)
  have hf_snd : ∀ p : ZMod q₁ × ZMod q₂, cast₂ (f p) = p.2 := fun p ↦ by
    rw [← chineseRemainder_snd_eq hcop]
    exact congrArg Prod.snd ((ZMod.chineseRemainder hcop).apply_symm_apply p)
  let g : ZMod q₁ × ZMod q₂ ≃ ZMod (q₁ * q₂) :=
    (Equiv.prodCongr (MulAction.toPerm u₂) (MulAction.toPerm u₁)).trans f
  have hg_fst : ∀ p : ZMod q₁ × ZMod q₂, cast₁ (g p) = (q₂ : ZMod q₁) * p.1 := fun p ↦ by
    simp [g, hf_fst, hu₂, MulAction.toPerm_apply, Units.smul_def, smul_eq_mul]
  have hg_snd : ∀ p : ZMod q₁ × ZMod q₂, cast₂ (g p) = (q₁ : ZMod q₂) * p.2 := fun p ↦ by
    simp [g, hf_snd, hu₁, MulAction.toPerm_apply, Units.smul_def, smul_eq_mul]
  have hg_eq : ∀ p : ZMod q₁ × ZMod q₂,
      g p = (q₂ : ZMod (q₁ * q₂)) * (p.1.val : ZMod (q₁ * q₂)) +
        (q₁ : ZMod (q₁ * q₂)) * (p.2.val : ZMod (q₁ * q₂)) := fun p ↦ by
    apply (ZMod.chineseRemainder hcop).injective
    ext
    · rw [chineseRemainder_fst_eq hcop, chineseRemainder_fst_eq hcop, hg_fst]
      simp [map_add, map_mul]
    · rw [chineseRemainder_snd_eq hcop, chineseRemainder_snd_eq hcop, hg_snd]
      simp [map_add, map_mul]
  let e := Equiv.prodCongr (MulAction.toPerm (u₂⁻¹ : (ZMod q₁)ˣ) : Equiv.Perm (ZMod q₁))
    (MulAction.toPerm (u₁⁻¹ : (ZMod q₂)ˣ) : Equiv.Perm (ZMod q₂))
  let h : ZMod q₁ × ZMod q₂ ≃ ZMod (q₁ * q₂) := e.trans g
  have hh_fst : ∀ p : ZMod q₁ × ZMod q₂, cast₁ (h p) = p.1 := fun p ↦ by
    dsimp [h, e]
    rw [hg_fst, Equiv.prodCongr_apply, Prod.map_fst, MulAction.toPerm_apply, Units.smul_def,
      smul_eq_mul, ← hu₂, ← mul_assoc, Units.mul_inv, one_mul]
  have hh_snd : ∀ p : ZMod q₁ × ZMod q₂, cast₂ (h p) = p.2 := fun p ↦ by
    dsimp [h, e]
    rw [hg_snd, Equiv.prodCongr_apply, Prod.map_snd, MulAction.toPerm_apply, Units.smul_def,
      smul_eq_mul, ← hu₁, ← mul_assoc, Units.mul_inv, one_mul]
  simp only [localF]
  rw [← Equiv.sum_comp h, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
  have hadd : ZMod.stdAddChar ((k : ZMod (q₁ * q₂)) * h (j₁, j₂)) =
      ZMod.stdAddChar (((u₂⁻¹ : (ZMod q₁)ˣ) : ZMod q₁) * (k : ZMod q₁) * j₁) *
        ZMod.stdAddChar (((u₁⁻¹ : (ZMod q₂)ˣ) : ZMod q₂) * (k : ZMod q₂) * j₂) := by
    have hge := hg_eq (e (j₁, j₂))
    change h (j₁, j₂) = _ at hge
    rw [hge, mul_add, AddChar.map_add_eq_mul]
    have ha1 : ZMod.stdAddChar ((k : ZMod (q₁ * q₂)) *
        ((q₂ : ZMod (q₁ * q₂)) * ((((u₂⁻¹ : (ZMod q₁)ˣ) : ZMod q₁) * j₁).val : ZMod (q₁ * q₂)))) =
        ZMod.stdAddChar (((u₂⁻¹ : (ZMod q₁)ˣ) : ZMod q₁) * (k : ZMod q₁) * j₁) := by
      have hz := ZMod.stdAddChar_intCast_natCast_mul (m := q₁) (n := q₂) rfl
        ((k : ℤ) * (((u₂⁻¹ : (ZMod q₁)ˣ) : ZMod q₁) * j₁).val)
      push_cast at hz
      rw [ZMod.natCast_zmod_val] at hz
      rw [show (k : ZMod (q₁ * q₂)) * ((q₂ : ZMod (q₁ * q₂)) *
          ((((u₂⁻¹ : (ZMod q₁)ˣ) : ZMod q₁) * j₁).val : ZMod (q₁ * q₂))) =
          (q₂ : ZMod (q₁ * q₂)) * ((k : ZMod (q₁ * q₂)) *
            ((((u₂⁻¹ : (ZMod q₁)ˣ) : ZMod q₁) * j₁).val : ZMod (q₁ * q₂))) by ring, hz]
      congr 1; ring
    have ha2 : ZMod.stdAddChar ((k : ZMod (q₁ * q₂)) *
        ((q₁ : ZMod (q₁ * q₂)) * ((((u₁⁻¹ : (ZMod q₂)ˣ) : ZMod q₂) * j₂).val : ZMod (q₁ * q₂)))) =
        ZMod.stdAddChar (((u₁⁻¹ : (ZMod q₂)ˣ) : ZMod q₂) * (k : ZMod q₂) * j₂) := by
      have hz := ZMod.stdAddChar_intCast_natCast_mul (m := q₂) (n := q₁) (mul_comm q₁ q₂)
        ((k : ℤ) * (((u₁⁻¹ : (ZMod q₂)ˣ) : ZMod q₂) * j₂).val)
      push_cast at hz
      rw [ZMod.natCast_zmod_val] at hz
      rw [show (k : ZMod (q₁ * q₂)) * ((q₁ : ZMod (q₁ * q₂)) *
          ((((u₁⁻¹ : (ZMod q₂)ˣ) : ZMod q₂) * j₂).val : ZMod (q₁ * q₂))) =
          (q₁ : ZMod (q₁ * q₂)) * ((k : ZMod (q₁ * q₂)) *
            ((((u₁⁻¹ : (ZMod q₂)ˣ) : ZMod q₂) * j₂).val : ZMod (q₁ * q₂))) by ring, hz]
      congr 1; ring
    have he1 : (e (j₁, j₂)).1 = ((u₂⁻¹ : (ZMod q₁)ˣ) : ZMod q₁) * j₁ := by
      simp [e, MulAction.toPerm_apply, Units.smul_def, smul_eq_mul]
    have he2 : (e (j₁, j₂)).2 = ((u₁⁻¹ : (ZMod q₂)ˣ) : ZMod q₂) * j₂ := by
      simp [e, MulAction.toPerm_apply, Units.smul_def, smul_eq_mul]
    rw [he1, he2, ha1, ha2]
  have hu₂_inv : ((q₂ : ZMod q₁)⁻¹.val : ZMod q₁) = ((u₂⁻¹ : (ZMod q₁)ˣ) : ZMod q₁) := by
    rw [ZMod.natCast_zmod_val]
    have hmul : (q₂ : ZMod q₁) * ((u₂⁻¹ : (ZMod q₁)ˣ) : ZMod q₁) = 1 := by
      rw [← hu₂, Units.mul_inv]
    exact (((ZMod.isUnit_iff_coprime q₂ q₁).mpr hcop.symm).mul_left_cancel
      (hmul.trans (natCast_mul_inv_zmod_of_coprime hcop.symm).symm)).symm
  have hu₁_inv : ((q₁ : ZMod q₂)⁻¹.val : ZMod q₂) = ((u₁⁻¹ : (ZMod q₂)ˣ) : ZMod q₂) := by
    rw [ZMod.natCast_zmod_val]
    have hmul : (q₁ : ZMod q₂) * ((u₁⁻¹ : (ZMod q₂)ˣ) : ZMod q₂) = 1 := by
      rw [← hu₁, Units.mul_inv]
    exact (((ZMod.isUnit_iff_coprime q₁ q₂).mpr hcop).mul_left_cancel
      (hmul.trans (natCast_mul_inv_zmod_of_coprime hcop).symm)).symm
  have hc0 : (![(r : ZMod (q₁ * q₂)), h (j₁, j₂)] ᵥ*
      (A : Matrix (Fin 2) (Fin 2) (ZMod (q₁ * q₂)))) 0 = 0 ↔
      (![(r : ZMod q₁), j₁] ᵥ* ((sl2ZModMulEquiv hcop A).1 : Matrix (Fin 2) (Fin 2) (ZMod q₁))) 0 = 0 ∧
      (![(r : ZMod q₂), j₂] ᵥ* ((sl2ZModMulEquiv hcop A).2 : Matrix (Fin 2) (Fin 2) (ZMod q₂))) 0 = 0 := by
    rw [← (ZMod.chineseRemainder hcop).injective.eq_iff, map_zero]
    have h01 : cast₁ ((![(r : ZMod (q₁ * q₂)), h (j₁, j₂)] ᵥ*
        (A : Matrix (Fin 2) (Fin 2) (ZMod (q₁ * q₂)))) 0) =
        (![(r : ZMod q₁), j₁] ᵥ*
          ((sl2ZModMulEquiv hcop A).1 : Matrix (Fin 2) (Fin 2) (ZMod q₁))) 0 := by
      simp only [vecMul_fin_two_apply, Matrix.cons_val_zero, map_add, map_mul, map_natCast, hh_fst]
      rfl
    have h02 : cast₂ ((![(r : ZMod (q₁ * q₂)), h (j₁, j₂)] ᵥ*
        (A : Matrix (Fin 2) (Fin 2) (ZMod (q₁ * q₂)))) 0) =
        (![(r : ZMod q₂), j₂] ᵥ*
          ((sl2ZModMulEquiv hcop A).2 : Matrix (Fin 2) (Fin 2) (ZMod q₂))) 0 := by
      simp only [vecMul_fin_two_apply, Matrix.cons_val_zero, map_add, map_mul, map_natCast, hh_snd]
      rfl
    rw [Prod.ext_iff, chineseRemainder_fst_eq hcop, chineseRemainder_snd_eq hcop]
    exact ⟨fun ⟨a, b⟩ ↦ ⟨h01.symm.trans a, h02.symm.trans b⟩,
      fun ⟨a, b⟩ ↦ ⟨h01.trans a, h02.trans b⟩⟩
  have h11 : cast₁ ((![(r : ZMod (q₁ * q₂)), h (j₁, j₂)] ᵥ*
      (A : Matrix (Fin 2) (Fin 2) (ZMod (q₁ * q₂)))) 1) =
      (![(r : ZMod q₁), j₁] ᵥ*
        ((sl2ZModMulEquiv hcop A).1 : Matrix (Fin 2) (Fin 2) (ZMod q₁))) 1 := by
    simp only [vecMul_fin_two_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      map_add, map_mul, map_natCast, hh_fst]
    rfl
  have h12 : cast₂ ((![(r : ZMod (q₁ * q₂)), h (j₁, j₂)] ᵥ*
      (A : Matrix (Fin 2) (Fin 2) (ZMod (q₁ * q₂)))) 1) =
      (![(r : ZMod q₂), j₂] ᵥ*
        ((sl2ZModMulEquiv hcop A).2 : Matrix (Fin 2) (Fin 2) (ZMod q₂))) 1 := by
    simp only [vecMul_fin_two_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      map_add, map_mul, map_natCast, hh_snd]
    rfl
  simp only [charWeightOne]
  by_cases h1 : (![(r : ZMod q₁), j₁] ᵥ*
      ((sl2ZModMulEquiv hcop A).1 : Matrix (Fin 2) (Fin 2) (ZMod q₁))) 0 = 0 <;>
  by_cases h2 : (![(r : ZMod q₂), j₂] ᵥ*
      ((sl2ZModMulEquiv hcop A).2 : Matrix (Fin 2) (Fin 2) (ZMod q₂))) 0 = 0
  · simp only [h1, h2, hc0, and_self, ↓reduceIte, MulChar.mul_apply,
      changeLevel_mul_changeLevel_apply_eq hcop]
    change χ₁ (cast₁ _) * χ₂ (cast₂ _) * _ = _
    rw [h11, h12, hadd]
    rw [show (((q₂ : ZMod q₁)⁻¹.val * k : ℕ) : ZMod q₁) =
        ((u₂⁻¹ : (ZMod q₁)ˣ) : ZMod q₁) * (k : ZMod q₁) by push_cast; rw [hu₂_inv]]
    rw [show (((q₁ : ZMod q₂)⁻¹.val * k : ℕ) : ZMod q₂) =
        ((u₁⁻¹ : (ZMod q₂)ˣ) : ZMod q₂) * (k : ZMod q₂) by push_cast; rw [hu₁_inv]]
    ring
  · simp [h1, h2, hc0]
  · simp [h1, h2, hc0]
  · simp [h1, h2, hc0]

end CRT

/-! ## Upper triangular matrices -/

section Borel

/-- `localF` at an upper triangular matrix: `[q ∣ r]·χ(d)·χ(k)·G(χ)`. -/
theorem localF_of_apply_one_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hprim : χ.IsPrimitive) (hinv : χ⁻¹ = χ)
    {A : Matrix.SpecialLinearGroup (Fin 2) (ZMod q)} (hA : A 1 0 = 0) (r k : ℕ) :
    localF q χ A r k =
      if q ∣ r then χ (A 1 1) * χ k * gaussSum χ ZMod.stdAddChar else 0 := by
  have hA00 : IsUnit (A 0 0) := by
    have hdet := A.det_coe
    rw [Matrix.det_fin_two, hA, mul_zero, sub_zero] at hdet
    exact isUnit_iff_exists_inv.mpr ⟨A 1 1, hdet⟩
  have hr_iff : (r : ZMod q) * A 0 0 = 0 ↔ q ∣ r := by
    rw [hA00.mul_left_eq_zero, ZMod.natCast_eq_zero_iff]
  simp only [localF]
  by_cases hqr : q ∣ r
  · simp only [hqr, ↓reduceIte]
    have hr0 : (r : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff r q).mpr hqr
    have hvec : ∀ j : ZMod q,
        charWeightOne q χ
          (![(r : ZMod q), j] ᵥ* (A : Matrix (Fin 2) (Fin 2) (ZMod q))) =
        χ (A 1 1) * χ j := by
      intro j
      have h0 : (![(r : ZMod q), j] ᵥ* (A : Matrix (Fin 2) (Fin 2) (ZMod q))) 0 = 0 := by
        simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hr0, hA]
      have h1 : (![(r : ZMod q), j] ᵥ* (A : Matrix (Fin 2) (Fin 2) (ZMod q))) 1 =
          j * A 1 1 := by
        simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hr0]
      simp [charWeightOne, h0, h1, map_mul, mul_comm]
    simp_rw [hvec, mul_assoc, ← Finset.mul_sum]
    have hshift : (∑ j : ZMod q, χ j * ZMod.stdAddChar ((k : ZMod q) * j)) =
        χ k * gaussSum χ ZMod.stdAddChar := by
      have hs := _root_.gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hprim (k : ZMod q)
      rw [hinv] at hs
      simpa [gaussSum, AddChar.mulShift_apply, mul_comm] using hs
    rw [hshift]
  · simp only [hqr, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have h0 : (![(r : ZMod q), j] ᵥ* (A : Matrix (Fin 2) (Fin 2) (ZMod q))) 0 ≠ 0 := by
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, hA, mul_zero, add_zero]
      exact mt hr_iff.mp hqr
    simp [charWeightOne, h0]

/-- For a modulus `a·b` with `gcd(a, b) = 1`, a character `χ₁·χ₂` with `χ₁` primitive and equal
to its inverse, and a matrix that is upper triangular modulo `a`: `localF` is
`[a ∣ r]·χ₁(d)·χ₁(b⁻¹k)·G(χ₁)` times the local sum at `b`. -/
theorem localF_mul_of_left_borel {a b : ℕ} [NeZero a] [NeZero b] (hcop : Nat.Coprime a b)
    {χ₁ : DirichletCharacter ℂ a} {χ₂ : DirichletCharacter ℂ b}
    (hprim : χ₁.IsPrimitive) (hinv : χ₁⁻¹ = χ₁)
    (A : Matrix.SpecialLinearGroup (Fin 2) (ZMod (a * b)))
    (hA : ZMod.castHom (dvd_mul_right a b) (ZMod a) (A 1 0) = 0) (r k : ℕ) :
    localF (a * b) (χ₁.changeLevel (dvd_mul_right a b) * χ₂.changeLevel (dvd_mul_left b a))
        A r k =
      if a ∣ r then
        χ₁ (ZMod.castHom (dvd_mul_right a b) (ZMod a) (A 1 1)) *
          χ₁ (((b : ZMod a)⁻¹.val * k : ℕ)) * gaussSum χ₁ ZMod.stdAddChar *
          localF b χ₂ (sl2ZModMulEquiv hcop A).2 r ((a : ZMod b)⁻¹.val * k)
      else 0 := by
  rw [localF_mul_equiv hcop A r k,
    localF_of_apply_one_zero hprim hinv (A := (sl2ZModMulEquiv hcop A).1) hA r _]
  split_ifs
  · rfl
  · rw [zero_mul]

/-- The local sum of `χ = χ₁·χ₂` modulo `q = a·b` at the reduction of an integral matrix whose
lower left entry is divisible by `a`. -/
theorem localF_map_of_dvd {q a b : ℕ} [NeZero q] [NeZero a] [NeZero b] (hq : q = a * b)
    (hcop : Nat.Coprime a b) {χ : DirichletCharacter ℂ q} {χ₁ : DirichletCharacter ℂ a}
    {χ₂ : DirichletCharacter ℂ b}
    (hχ : ∀ x : ℤ, χ (x : ZMod q) = χ₁ (x : ZMod a) * χ₂ (x : ZMod b))
    (hprim : χ₁.IsPrimitive) (hinv : χ₁⁻¹ = χ₁)
    (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) (hM : (a : ℤ) ∣ M 1 0) (r k : ℕ) :
    localF q χ (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod q)) M) r k =
      if a ∣ r then
        χ₁ ((M 1 1 : ℤ) : ZMod a) * χ₁ (((b : ZMod a)⁻¹.val * k : ℕ)) *
          gaussSum χ₁ ZMod.stdAddChar *
          localF b χ₂ (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod b)) M) r
            ((a : ZMod b)⁻¹.val * k)
      else 0 := by
  subst hq
  have hχeq : χ = χ₁.changeLevel (dvd_mul_right a b) * χ₂.changeLevel (dvd_mul_left b a) := by
    refine MulChar.ext' fun x ↦ ?_
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
    have e1 : ZMod.castHom (dvd_mul_right a b) (ZMod a) ((n : ℤ) : ZMod (a * b)) = (n : ZMod a) :=
      map_intCast _ n
    have e2 : ZMod.castHom (dvd_mul_left b a) (ZMod b) ((n : ℤ) : ZMod (a * b)) = (n : ZMod b) :=
      map_intCast _ n
    rw [MulChar.mul_apply, changeLevel_mul_changeLevel_apply_eq hcop, e1, e2, hχ]
  have h10 : ZMod.castHom (dvd_mul_right a b) (ZMod a)
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (a * b))) M) 1 0) = 0 := by
    rw [Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast, map_intCast,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hM
  have h11 : ZMod.castHom (dvd_mul_right a b) (ZMod a)
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (a * b))) M) 1 1) =
      ((M 1 1 : ℤ) : ZMod a) := by
    rw [Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast, map_intCast]
  have h2 : (sl2ZModMulEquiv hcop
      (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (a * b))) M)).2 =
      Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod b)) M := by
    ext i j
    change ZMod.castHom (dvd_mul_left b a) (ZMod b)
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (a * b))) M) i j) = _
    rw [Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast, map_intCast,
      Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast]
  rw [hχeq, localF_mul_of_left_borel hcop hprim hinv _ h10 r k, h11, h2]

end Borel

/-! ## The genus sums of formula (F) -/

section Genus

/-- The genus divisor sum with a weight on the codivisor:
`∑_{d ∣ n} χ_{D₁}(d)·χ_{D₂}(n/d)·w(n/d)`. For `w = χ_{D₀}` with `D₀` prime to `D₂` this is
`rGenus D₁ (D₂ D₀)`. -/
noncomputable def rGenusTw (D₁ D₂ : ℤ) [NeZero D₁.natAbs] [NeZero D₂.natAbs]
    (h₁ : Int.IsFundamentalDiscr D₁) (h₂ : Int.IsFundamentalDiscr D₂) (w : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ d ∈ n.divisors, chiD h₁ d * (chiD h₂ (n / d) * w (n / d))

/-- One term of the genus sum of formula (F): the sum over the splittings `D = D₁ D₂` into
products of prime discriminants with every prime of `D₁` dividing `n₁`, of
`χ_{D₁}(−N)·r_{D₁, D₂}(n₁)·r_{D₁, D₂}(n₂)`, the divisor sums `r` carrying the weight `w` on the
codivisor. -/
noncomputable def genusTermTw (N : ℕ) {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) (w : ℕ → ℂ) (n₁ n₂ : ℕ) : ℂ :=
  ∑ S ∈ (primeDiscrsOf hD_fund).powerset.filter
      (fun S ↦ ∀ P ∈ S, primeOfPrimeDiscr P ∣ n₁),
    if hS : S ⊆ primeDiscrsOf hD_fund then
      let D₁ := ∏ P ∈ S, P
      let D₂ := ∏ Q ∈ primeDiscrsOf hD_fund \ S, Q
      letI : NeZero D₁.natAbs :=
        neZero_natAbs_of_isFundamentalDiscr (isFundamentalDiscr_prod_subset hD_fund hS)
      letI : NeZero D₂.natAbs :=
        neZero_natAbs_of_isFundamentalDiscr
          (isFundamentalDiscr_prod_subset hD_fund Finset.sdiff_subset)
      chiD (isFundamentalDiscr_prod_subset hD_fund hS) (-N : ℤ) *
        rGenusTw D₁ D₂ (isFundamentalDiscr_prod_subset hD_fund hS)
          (isFundamentalDiscr_prod_subset hD_fund Finset.sdiff_subset) w n₁ *
        rGenusTw D₁ D₂ (isFundamentalDiscr_prod_subset hD_fund hS)
          (isFundamentalDiscr_prod_subset hD_fund Finset.sdiff_subset) w n₂
    else 0

/-- The interior term of formula (F): the sum of `genusTermTw N n₁ n₂` over `n₁ + N n₂ = M`,
`n₁, n₂ ≥ 1`. For `w = 1` and `M = m|D|` this is `GrossTraceLocal.grossTraceInterior N`. -/
noncomputable def genusInteriorTw (N : ℕ) {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) (w : ℕ → ℂ) (M : ℕ) : ℂ :=
  ∑ n₁ ∈ (Finset.Icc 1 (M - 1)).filter (fun n₁ ↦ N ∣ M - n₁),
    genusTermTw N hD_fund w n₁ ((M - n₁) / N)

theorem chiPrime_prod_eq_chiD {D : ℤ} (hD_fund : Int.IsFundamentalDiscr D)
    {S : Finset ℤ} (hS : S ⊆ primeDiscrsOf hD_fund) (n : ℤ) :
    let D₁ := ∏ P ∈ S, P
    letI : NeZero D₁.natAbs :=
      neZero_natAbs_of_isFundamentalDiscr (isFundamentalDiscr_prod_subset hD_fund hS)
    ∏ P ∈ S, chiPrime P n = chiD (isFundamentalDiscr_prod_subset hD_fund hS) n := by
  dsimp only
  rw [chiD, fundamentalDiscriminantCharCast_apply,
    fundamentalDiscriminantChar_apply_int (isFundamentalDiscr_prod_subset hD_fund hS)
      (fun P hP ↦ (primeDiscrsOf_spec hD_fund).1 P (hS hP)) rfl n]
  rw [genusCharFun_def]
  push_cast
  refine Finset.prod_congr rfl fun P hP ↦ ?_
  have hP_pd := (primeDiscrsOf_spec hD_fund).1 P (hS hP)
  have : NeZero P.natAbs := neZero_natAbs_of_isFundamentalDiscr hP_pd.isFundamentalDiscr
  simp only [chiPrime, dite_eq_left hP_pd, chiD, fundamentalDiscriminantCharCast_apply,
    fundamentalDiscriminantChar_intCast, primeDiscriminantCharFun_eq_kroneckerSym hP_pd]

/-- **The genus sum identity with weights.** For `n₁ + N n₂ = m|D|`, `gcd(N, D) = 1`, a factor
`a` prime to `D` on the divisors and weights `w` on the codivisors, the sum of the local trace
sums over `r₁ ∣ n₁`, `r₂ ∣ n₂` is the genus sum of `genusInteriorTw`. -/
theorem sum_divisors_localTraceSum_twist (N a : ℕ) {D : ℤ} [NeZero D.natAbs]
    (hD_fund : Int.IsFundamentalDiscr D) (hND : Nat.Coprime N D.natAbs)
    (haD : Nat.Coprime a D.natAbs) (w : ℕ → ℂ) {m n₁ n₂ : ℕ}
    (hsum : n₁ + N * n₂ = m * D.natAbs) :
    ∑ r₁ ∈ n₁.divisors, ∑ r₂ ∈ n₂.divisors,
      w (n₁ / r₁) * w (n₂ / r₂) *
        localTraceSum D.natAbs (chiD hD_fund) N hND (a * r₁) (n₁ / r₁) (a * r₂) (n₂ / r₂) =
      genusTermTw N hD_fund w n₁ n₂ := by
  rw [genusTermTw]
  have hspec := (primeDiscrsOf_spec hD_fund).1
  have hprod := primeDiscrsOf_prod hD_fund
  have hpt : ∀ r₁ ∈ n₁.divisors, ∀ r₂ ∈ n₂.divisors,
      localTraceSum D.natAbs (chiD hD_fund) N hND (a * r₁) (n₁ / r₁) (a * r₂) (n₂ / r₂) =
        ∑ S ∈ (primeDiscrsOf hD_fund).powerset.filter
            (fun S ↦ ∀ P ∈ S, primeOfPrimeDiscr P ∣ n₁),
          (∏ P ∈ S, (chiPrime P (-N : ℤ) * chiPrime P r₁ * chiPrime P r₂)) *
            (∏ Q ∈ primeDiscrsOf hD_fund \ S,
              (chiPrime Q ((n₁ / r₁ : ℕ) : ℤ) * chiPrime Q ((n₂ / r₂ : ℕ) : ℤ))) := by
    intro r₁ hr₁ r₂ hr₂
    rw [localTraceSum_eq_prod_primeDiscrsOf hD_fund N hND (a * r₁) (n₁ / r₁) (a * r₂) (n₂ / r₂)]
    have hrk : r₁ * (n₁ / r₁) = n₁ := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hr₁)
    have hrk2 : r₂ * (n₂ / r₂) = n₂ := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hr₂)
    have hterm : ∀ P ∈ primeDiscrsOf hD_fund,
        localTracePrime P N (a * r₁) (n₁ / r₁) (a * r₂) (n₂ / r₂) =
          chiPrime P ((n₁ / r₁ : ℕ) : ℤ) * chiPrime P ((n₂ / r₂ : ℕ) : ℤ) +
            if primeOfPrimeDiscr P ∣ n₁ then
              chiPrime P (-N : ℤ) * chiPrime P r₁ * chiPrime P r₂
            else 0 := by
      intro P hP
      have hP_pd : IsPrimeDiscriminant P := hspec P hP
      have hP_fd := hP_pd.isFundamentalDiscr
      have : NeZero P.natAbs := neZero_natAbs_of_isFundamentalDiscr hP_fd
      have hPD : P.natAbs ∣ D.natAbs := by
        rw [← hprod, Int.natAbs_prod]
        exact Finset.dvd_prod_of_mem _ hP
      have hNP : Nat.Coprime N P.natAbs := hND.coprime_dvd_right hPD
      have haP : Nat.Coprime a P.natAbs := haD.coprime_dvd_right hPD
      obtain ⟨mP, hmP, hPm⟩ := exists_pow_eq_natAbs_of_isPrimeDiscriminant hP_pd
      have hpP : (primeOfPrimeDiscr P).Prime := primeOfPrimeDiscr_prime hP_pd
      have hpa : Nat.Coprime (primeOfPrimeDiscr P) a := by
        have hd : primeOfPrimeDiscr P ∣ P.natAbs := by
          rw [hPm]
          exact dvd_pow_self _ (by omega)
        exact (Nat.Coprime.coprime_dvd_right hd haP).symm
      have hcongP : P.natAbs ∣ a * r₁ * (n₁ / r₁) + N * (a * r₂ * (n₂ / r₂)) := by
        have : a * r₁ * (n₁ / r₁) + N * (a * r₂ * (n₂ / r₂)) = a * (m * D.natAbs) := by
          rw [← hsum, mul_assoc, hrk, mul_assoc a r₂, hrk2]
          ring
        rw [this]
        exact (hPD.mul_left m).mul_left a
      have hquad : (chiD hP_fd).IsQuadratic := fundamentalDiscriminantCharCast_isQuadratic hP_fd
      have hl := localTraceSum_primePow hpP hmP hPm (chiD hP_fd)
        (isPrimitive_fundamentalDiscriminantCharCast hP_fd) hquad
        N hNP (a * r₁) (n₁ / r₁) (a * r₂) (n₂ / r₂) hcongP
      have hiff : primeOfPrimeDiscr P ∣ a * r₁ * (n₁ / r₁) ↔ primeOfPrimeDiscr P ∣ n₁ := by
        rw [mul_assoc, hrk]
        exact hpa.dvd_mul_left
      have ha2 : chiD hP_fd (a : ZMod P.natAbs) * chiD hP_fd (a : ZMod P.natAbs) = 1 := by
        obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime a P.natAbs).mpr haP
        rw [← hu]
        exact TauTrack.S75.TwistFricke.apply_mul_self_of_isQuadratic hquad u
      simp only [localTracePrime, chiPrime, dite_eq_left hP_pd, dite_eq_left hNP]
      rw [hl]
      simp only [hiff, Int.cast_natCast, Int.cast_neg, Nat.cast_mul, map_mul]
      split_ifs
      · linear_combination (chiD hP_fd (-(N : ZMod P.natAbs)) * chiD hP_fd (r₁ : ZMod P.natAbs) *
          chiD hP_fd (r₂ : ZMod P.natAbs)) * ha2
      · rfl
    rw [Finset.prod_congr rfl hterm, Finset.prod_add]
    have hbij :
        ∑ t ∈ (primeDiscrsOf hD_fund).powerset,
            (∏ i ∈ t, chiPrime i ((n₁ / r₁ : ℕ) : ℤ) * chiPrime i ((n₂ / r₂ : ℕ) : ℤ)) *
              ∏ i ∈ primeDiscrsOf hD_fund \ t,
                (if primeOfPrimeDiscr i ∣ n₁ then
                  chiPrime i (-↑N) * chiPrime i ↑r₁ * chiPrime i ↑r₂ else 0) =
          ∑ S ∈ (primeDiscrsOf hD_fund).powerset,
            (∏ P ∈ S, if primeOfPrimeDiscr P ∣ n₁ then
                chiPrime P (-↑N) * chiPrime P ↑r₁ * chiPrime P ↑r₂ else 0) *
              ∏ Q ∈ primeDiscrsOf hD_fund \ S,
                chiPrime Q ((n₁ / r₁ : ℕ) : ℤ) * chiPrime Q ((n₂ / r₂ : ℕ) : ℤ) := by
      refine Finset.sum_bij (fun t _ ↦ primeDiscrsOf hD_fund \ t) ?_ ?_ ?_ ?_
      · intro t ht
        exact Finset.mem_powerset.mpr Finset.sdiff_subset
      · intro t₁ ht₁ t₂ ht₂ heq
        have ht₁' := Finset.mem_powerset.mp ht₁
        have ht₂' := Finset.mem_powerset.mp ht₂
        have h1 := congrArg (primeDiscrsOf hD_fund \ ·) heq
        simpa only [Finset.sdiff_sdiff_eq_self ht₁', Finset.sdiff_sdiff_eq_self ht₂'] using h1
      · intro S hS
        have hS' := Finset.mem_powerset.mp hS
        exact ⟨primeDiscrsOf hD_fund \ S, Finset.mem_powerset.mpr Finset.sdiff_subset,
          Finset.sdiff_sdiff_eq_self hS'⟩
      · intro t ht
        have ht' := Finset.mem_powerset.mp ht
        rw [Finset.sdiff_sdiff_eq_self ht', mul_comm]
    rw [hbij, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    split_ifs with hdiv
    · congr 1
      refine Finset.prod_congr rfl fun P hP ↦ ?_
      simp [hdiv P hP]
    · push Not at hdiv
      obtain ⟨P, hPS, hPndvd⟩ := hdiv
      have h0 : ∏ P ∈ S, (if primeOfPrimeDiscr P ∣ n₁ then
          chiPrime P (-N : ℤ) * chiPrime P r₁ * chiPrime P r₂ else 0) = 0 :=
        Finset.prod_eq_zero hPS (by simp [hPndvd])
      rw [h0, zero_mul]
  calc ∑ r₁ ∈ n₁.divisors, ∑ r₂ ∈ n₂.divisors,
        w (n₁ / r₁) * w (n₂ / r₂) *
          localTraceSum D.natAbs (chiD hD_fund) N hND (a * r₁) (n₁ / r₁) (a * r₂) (n₂ / r₂)
      = ∑ r₁ ∈ n₁.divisors, ∑ r₂ ∈ n₂.divisors,
          ∑ S ∈ (primeDiscrsOf hD_fund).powerset.filter
              (fun S ↦ ∀ P ∈ S, primeOfPrimeDiscr P ∣ n₁),
            w (n₁ / r₁) * w (n₂ / r₂) *
              ((∏ P ∈ S, (chiPrime P (-N : ℤ) * chiPrime P r₁ * chiPrime P r₂)) *
                (∏ Q ∈ primeDiscrsOf hD_fund \ S,
                  (chiPrime Q ((n₁ / r₁ : ℕ) : ℤ) * chiPrime Q ((n₂ / r₂ : ℕ) : ℤ)))) := by
          refine Finset.sum_congr rfl fun r₁ hr₁ ↦ Finset.sum_congr rfl fun r₂ hr₂ ↦ ?_
          rw [hpt r₁ hr₁ r₂ hr₂, Finset.mul_sum]
    _ = ∑ S ∈ (primeDiscrsOf hD_fund).powerset.filter
            (fun S ↦ ∀ P ∈ S, primeOfPrimeDiscr P ∣ n₁),
          ∑ r₁ ∈ n₁.divisors, ∑ r₂ ∈ n₂.divisors,
            w (n₁ / r₁) * w (n₂ / r₂) *
              ((∏ P ∈ S, (chiPrime P (-N : ℤ) * chiPrime P r₁ * chiPrime P r₂)) *
                (∏ Q ∈ primeDiscrsOf hD_fund \ S,
                  (chiPrime Q ((n₁ / r₁ : ℕ) : ℤ) * chiPrime Q ((n₂ / r₂ : ℕ) : ℤ)))) := by
          trans ∑ r₁ ∈ n₁.divisors,
              ∑ S ∈ (primeDiscrsOf hD_fund).powerset.filter
                  (fun S ↦ ∀ P ∈ S, primeOfPrimeDiscr P ∣ n₁),
                ∑ r₂ ∈ n₂.divisors,
                  w (n₁ / r₁) * w (n₂ / r₂) *
                    ((∏ P ∈ S, (chiPrime P (-N : ℤ) * chiPrime P r₁ * chiPrime P r₂)) *
                      (∏ Q ∈ primeDiscrsOf hD_fund \ S,
                        (chiPrime Q ((n₁ / r₁ : ℕ) : ℤ) * chiPrime Q ((n₂ / r₂ : ℕ) : ℤ))))
          · exact Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_comm
          exact Finset.sum_comm
    _ = _ := by
          refine Finset.sum_congr rfl fun S hS ↦ ?_
          have hSsub : S ⊆ primeDiscrsOf hD_fund :=
            Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
          rw [dite_eq_left hSsub]
          set D₁ := ∏ P ∈ S, P
          set D₂ := ∏ Q ∈ primeDiscrsOf hD_fund \ S, Q
          have : NeZero D₁.natAbs :=
            neZero_natAbs_of_isFundamentalDiscr (isFundamentalDiscr_prod_subset hD_fund hSsub)
          have : NeZero D₂.natAbs :=
            neZero_natAbs_of_isFundamentalDiscr
              (isFundamentalDiscr_prod_subset hD_fund
                (Finset.sdiff_subset : primeDiscrsOf hD_fund \ S ⊆ _))
          have hfactor : ∀ r₁ r₂ : ℕ,
              w (n₁ / r₁) * w (n₂ / r₂) *
              ((∏ P ∈ S, (chiPrime P (-N : ℤ) * chiPrime P r₁ * chiPrime P r₂)) *
                (∏ Q ∈ primeDiscrsOf hD_fund \ S,
                  (chiPrime Q ((n₁ / r₁ : ℕ) : ℤ) * chiPrime Q ((n₂ / r₂ : ℕ) : ℤ)))) =
              chiD (isFundamentalDiscr_prod_subset hD_fund hSsub) (-N : ℤ) *
                ((chiD (isFundamentalDiscr_prod_subset hD_fund hSsub) r₁ *
                  (chiD (isFundamentalDiscr_prod_subset hD_fund
                    (Finset.sdiff_subset : primeDiscrsOf hD_fund \ S ⊆ _))
                    ((n₁ / r₁ : ℕ) : ℤ) * w (n₁ / r₁))) *
                 (chiD (isFundamentalDiscr_prod_subset hD_fund hSsub) r₂ *
                  (chiD (isFundamentalDiscr_prod_subset hD_fund
                    (Finset.sdiff_subset : primeDiscrsOf hD_fund \ S ⊆ _))
                    ((n₂ / r₂ : ℕ) : ℤ) * w (n₂ / r₂)))) := by
            intro r₁ r₂
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
            rw [chiPrime_prod_eq_chiD hD_fund hSsub (-N : ℤ),
              chiPrime_prod_eq_chiD hD_fund hSsub r₁,
              chiPrime_prod_eq_chiD hD_fund hSsub r₂,
              chiPrime_prod_eq_chiD hD_fund
                (Finset.sdiff_subset : primeDiscrsOf hD_fund \ S ⊆ _) ((n₁ / r₁ : ℕ) : ℤ),
              chiPrime_prod_eq_chiD hD_fund
                (Finset.sdiff_subset : primeDiscrsOf hD_fund \ S ⊆ _) ((n₂ / r₂ : ℕ) : ℤ)]
            simp only [Int.cast_natCast, Int.cast_neg]
            ring
          rw [Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ hfactor r₁ r₂]
          rw [Finset.sum_congr rfl fun r₁ _ ↦ (Finset.mul_sum _ _ _).symm, ← Finset.mul_sum,
            ← Finset.sum_mul_sum]
          simp only [rGenusTw, mul_assoc, Int.cast_natCast, Int.cast_neg]

end Genus

end TauTrack.GrossZagier.TunnellClasses
