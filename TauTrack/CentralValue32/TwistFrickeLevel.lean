
import TauTrack.S75.TwistFricke


/-!
Let `f ∈ S₂(Γ₀(N))` satisfy `f(−1/(Nz)) = c₀ z² f(z)` (so `f` is an eigenform of the normalized
Fricke involution `W_N` with eigenvalue `c₀/N`), and let `ψ` be a primitive quadratic character
modulo `r`, `gcd(N, r) = 1`. Tau Ceti's `CuspForm.twist` makes `f ⊗ ψ = Σ ψ(n) aₙ qⁿ` a cusp form on
`Γ₁(N r²)`. This file computes its Fricke transform, generalising S75's `TwistFricke` (level `2`,
weight `10`) to every level and weight `2`.

* **The matrix identity** (`translate_fricke`). If `r ∣ Nuv + 1`, the matrix
  `γ = ((Nuv+1)/r, u; Nv, r)` lies in `Γ₀(N)` and `(1, u/r; 0, 1) W_{Nr²} = r γ W_N (1, v/r; 0, 1)`,
  so `f(u/r − 1/(Nr²z)) = c₀ r² z² f(z + v/r)`.
* **The Birch sum** `H_ψ(τ) = Σ_{a mod r} ψ(a) f(τ + a/r)` (`birch_fricke`): the involution
  `u ↦ −(Nu)⁻¹` of `(ℤ/r)ˣ` matches the translates, and `ψ(−(Nu)⁻¹) = ψ(−N) ψ(u)`, so
  `H_ψ(−1/(Nr²z)) = c₀ r² z² ψ(−N) H_ψ(z)`.
* **The twist** (`twistForm`, `twistForm_apply`, `normalizedFricke_twistForm`):
  `f ⊗ ψ = r⁻¹ g(ψ) ψ(−1) H_ψ`, hence `W_{Nr²}(f ⊗ ψ) = (c₀ ψ(−N)/N) (f ⊗ ψ)`.
* **The functional equation and the central zero** (`twistForm_functional_equation`,
  `L_twistForm_one_eq_zero`): `Λ(f ⊗ ψ, 2 − s) = −(c₀ψ(−N)/N) Λ(f ⊗ ψ, s)`; when
  `c₀ ψ(−N) = N` the sign is `−1` and `L(f ⊗ ψ, 1) = 0`.

For a newform the root number is `w(f) = −c₀/N`, and the sign of the twist is `w(f) ψ(−N)`: the
classical twisting rule (Birch; Atkin–Li 1978 for the pseudo-eigenvalue).
-/

open UpperHalfPlane hiding I
open Complex ModularForm TauCeti CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace TauTrack.CentralValue32.FrickeLevel

open TauTrack.S75.TwistFricke (coe_frickeGL_smul sum_mulChar_eq_sum_units iota iotaEquiv
  two_mul_iota_add_one apply_mul_self_of_isQuadratic)

/-! ## The matrix identity -/

section Matrix

variable {N : ℕ} [NeZero N]

/-- **The Atkin–Li matrix identity at level `N`**: if `f(−1/(Nz)) = c₀ z² f(z)` and `r ∣ Nuv + 1`,
then `f(u/r − 1/(Nr²z)) = c₀ r² z² f(z + v/r)`. -/
theorem translate_fricke (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) {c₀ : ℂ}
    (hf : ∀ z : ℍ, f (frickeGL ℝ N • z) = c₀ * (z : ℂ) ^ 2 * f z)
    {r L : ℕ} [NeZero r] [NeZero L] (hL : L = N * r ^ 2) {u v : ℤ}
    (huv : (r : ℤ) ∣ N * u * v + 1) (z : ℍ) :
    f (((u : ℝ) / r) +ᵥ (frickeGL ℝ L • z)) =
      c₀ * (r : ℂ) ^ 2 * (z : ℂ) ^ 2 * f (((v : ℝ) / r) +ᵥ z) := by
  obtain ⟨a, ha⟩ := huv
  set y : ℍ := ((v : ℝ) / r) +ᵥ z with hy
  let γ : SL(2, ℤ) := ⟨!![a, u; (N : ℤ) * v, r], by
    simp only [Matrix.det_fin_two_of]
    linarith⟩
  have hγ : γ ∈ Gamma0 N := by
    rw [Gamma0_mem]
    simp only [γ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.empty_val', Matrix.cons_val_fin_one, Int.cast_mul, Int.cast_natCast]
    rw [ZMod.natCast_self, zero_mul]
  have hmem : mapGL ℝ γ ∈ (Gamma0 N).map (mapGL ℝ) := Subgroup.mem_map_of_mem _ hγ
  have hr : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hz : (z : ℂ) ≠ 0 := ne_zero z
  have hy0 : (y : ℂ) ≠ 0 := ne_zero y
  have hyc : (y : ℂ) = v / r + z := by rw [hy, coe_vadd]; push_cast; ring
  have e : ∀ i j, ((mapGL ℝ γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j =
      ((!![a, u; (N : ℤ) * v, (r : ℤ)] : Matrix (Fin 2) (Fin 2) ℤ) i j : ℝ) := fun i j ↦ by
    rw [mapGL_coe_matrix]
    rfl
  have hvz : (v : ℂ) + r * z ≠ 0 := by
    rw [show (v : ℂ) + r * z = r * (v / r + z) by field_simp]
    rw [← hyc]
    exact mul_ne_zero hr hy0
  have hden : denom (mapGL ℝ γ) ((frickeGL ℝ N • y : ℍ) : ℂ) = r * z / y := by
    rw [UpperHalfPlane.denom, e, e, coe_frickeGL_smul N y]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [hyc]
    push_cast
    field_simp
    ring
  have hpt : ((u : ℝ) / r) +ᵥ (frickeGL ℝ L • z) = mapGL ℝ γ • (frickeGL ℝ N • y) := by
    apply UpperHalfPlane.ext
    rw [coe_vadd, coe_frickeGL_smul, UpperHalfPlane.coe_smul_of_det_pos (by simp),
      coe_frickeGL_smul, UpperHalfPlane.num, UpperHalfPlane.denom, e, e, e, e]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [hyc, hL]
    push_cast
    have haC : ((N : ℂ) * u * v + 1) = r * a := by exact_mod_cast ha
    field_simp
    linear_combination (-(r : ℂ) * z) * haC
  rw [hpt, SlashInvariantForm.slash_action_eqn'' f hmem, hf, hden]
  field_simp

end Matrix

/-! ## The Birch sum and its Fricke transform -/

section Birch

variable {N : ℕ} [NeZero N] {r : ℕ} [NeZero r]

omit [NeZero r] in
/-- For a quadratic `χ` and units `t, u`: `χ(−(tu)⁻¹) = χ(−t) χ(u)`. -/
theorem apply_iota_of_isQuadratic {χ : MulChar (ZMod r) ℂ} (hχ : χ.IsQuadratic)
    (t u : (ZMod r)ˣ) : χ (iota t u) = χ (-(t : ZMod r)) * χ u := by
  set x : (ZMod r)ˣ := -(t * u) with hx
  have hxv : (x : ZMod r) = -(t : ZMod r) * u := by rw [hx, Units.val_neg, Units.val_mul]; ring
  have hinv : iota t u = x⁻¹ := by rw [iota, hx, inv_neg]
  have h1 : χ (iota t u) * χ x = 1 := by
    rw [hinv, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  have h2 := apply_mul_self_of_isQuadratic hχ x
  have h3 : χ (iota t u) = χ x := by
    calc χ (iota t u) = χ (iota t u) * (χ x * χ x) := by rw [h2, mul_one]
      _ = χ x := by rw [← mul_assoc, h1, one_mul]
  rw [h3, hxv, map_mul]

/-- **The Birch sum** `H_ψ(τ) = Σ_{a mod r} ψ(a) f(τ + a/r)`. -/
noncomputable def birch (f : ℍ → ℂ) (ψ : DirichletCharacter ℂ r) (τ : ℍ) : ℂ :=
  ∑ a : ZMod r, ψ a * f (((a.val : ℝ) / r) +ᵥ τ)

/-- **`W_{Nr²}` on the Birch sum**: for a quadratic `ψ` modulo `r` prime to `N`,
`H_ψ(−1/(Nr²z)) = c₀ r² z² ψ(−N) H_ψ(z)`. -/
theorem birch_fricke (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) {c₀ : ℂ}
    (hf : ∀ z : ℍ, f (frickeGL ℝ N • z) = c₀ * (z : ℂ) ^ 2 * f z)
    {ψ : DirichletCharacter ℂ r} (hψ : ψ.IsQuadratic) {t : (ZMod r)ˣ}
    (ht : (t : ZMod r) = N) {L : ℕ} [NeZero L] (hL : L = N * r ^ 2) (z : ℍ) :
    birch f ψ (frickeGL ℝ L • z) =
      c₀ * (r : ℂ) ^ 2 * (z : ℂ) ^ 2 * ψ (-(N : ZMod r)) * birch f ψ z := by
  unfold birch
  rw [sum_mulChar_eq_sum_units ψ (fun a ↦ f (((a.val : ℝ) / r) +ᵥ (frickeGL ℝ L • z))),
    sum_mulChar_eq_sum_units ψ (fun a ↦ f (((a.val : ℝ) / r) +ᵥ z))]
  have hsq : ψ (-(N : ZMod r)) * ψ (-(N : ZMod r)) = 1 := by
    have := apply_mul_self_of_isQuadratic hψ (-t)
    rwa [Units.val_neg, ht] at this
  have key : ∀ u : (ZMod r)ˣ,
      ψ u * f ((((u : ZMod r).val : ℝ) / r) +ᵥ (frickeGL ℝ L • z)) =
        c₀ * (r : ℂ) ^ 2 * (z : ℂ) ^ 2 * ψ (-(N : ZMod r)) *
          (ψ (iota t u) * f ((((iota t u : ZMod r).val : ℝ) / r) +ᵥ z)) := by
    intro u
    have hdvd : (r : ℤ) ∣ N * ((u : ZMod r).val : ℤ) * ((iota t u : ZMod r).val : ℤ) + 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← ht]
      exact two_mul_iota_add_one t u
    have h := translate_fricke f hf hL hdvd z
    simp only [Int.cast_natCast] at h
    rw [h, apply_iota_of_isQuadratic hψ, ht]
    linear_combination (-(c₀ * (r : ℂ) ^ 2 * (z : ℂ) ^ 2 * ψ u *
      f ((((iota t u : ZMod r).val : ℝ) / r) +ᵥ z))) * hsq
  have hsum : ∑ u : (ZMod r)ˣ, ψ (iota t u) * f ((((iota t u : ZMod r).val : ℝ) / r) +ᵥ z) =
      ∑ u : (ZMod r)ˣ, ψ u * f ((((u : ZMod r).val : ℝ) / r) +ᵥ z) :=
    Fintype.sum_equiv (iotaEquiv t) _ _ fun _ ↦ rfl
  rw [Finset.sum_congr rfl fun u _ ↦ key u, ← Finset.mul_sum, hsum]

end Birch

/-! ## The twist `f ⊗ ψ` and its Fricke eigenvalue -/

section Twist

variable {N : ℕ} [NeZero N] {r : ℕ} [NeZero r]

instance neZero_level : NeZero (N * r ^ 2) :=
  ⟨mul_ne_zero (NeZero.ne N) (pow_ne_zero 2 (NeZero.ne r))⟩

omit [NeZero N] [NeZero r] in
theorem mul_dvd_level : N * r ∣ N * r ^ 2 := by
  rw [sq, ← mul_assoc]
  exact dvd_mul_right _ _

omit [NeZero N] [NeZero r] in
theorem mul_self_dvd_level : r * r ∣ N * r ^ 2 := by
  rw [sq]
  exact dvd_mul_left _ _

/-- **The twist `f ⊗ ψ = Σ ψ(n) aₙ qⁿ`** of `f ∈ S₂(Γ₀(N))`, on `Γ₁(Nr²)`, as Tau Ceti's
`CuspForm.twist` of the restriction of `f` to `Γ₁(N)`. -/
noncomputable def twistForm (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)
    (ψ : DirichletCharacter ℂ r) : CuspForm ((Gamma1 (N * r ^ 2)).map (mapGL ℝ)) 2 :=
  CuspForm.twist (ψ : ZMod r → ℂ) mul_dvd_level mul_self_dvd_level
    (CuspForm.restrict (Subgroup.map_mono (Gamma1_in_Gamma0 N)) f)

omit [NeZero N] in
theorem qExpansion_twistForm_coeff (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)
    (ψ : DirichletCharacter ℂ r) (n : ℕ) :
    (qExpansion 1 (twistForm f ψ)).coeff n = ψ n * (qExpansion 1 f).coeff n := by
  rw [twistForm, CuspForm.qExpansion_twist_coeff, CuspForm.coe_restrict]

omit [NeZero N] in
/-- For primitive quadratic `ψ`, the twist is a multiple of the Birch sum:
`f ⊗ ψ = r⁻¹ g(ψ) ψ(−1) H_ψ` (Mathlib's `𝓕ψ = g(ψ) ψ⁻¹(−·)`). -/
theorem twistForm_apply (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2)
    {ψ : DirichletCharacter ℂ r} (hprim : ψ.IsPrimitive) (hψ : ψ.IsQuadratic) (τ : ℍ) :
    twistForm f ψ τ = (r : ℂ)⁻¹ * gaussSum ψ ZMod.stdAddChar * ψ (-1) * birch f ψ τ := by
  rw [twistForm, CuspForm.twist_apply, birch, Finset.mul_sum, Finset.mul_sum,
    CuspForm.coe_restrict]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hprim.fourierTransform_eq_inv_mul_gaussSum, hψ.inv, neg_eq_neg_one_mul, map_mul]
  ring

theorem twistForm_fricke_apply (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) {c₀ : ℂ}
    (hf : ∀ z : ℍ, f (frickeGL ℝ N • z) = c₀ * (z : ℂ) ^ 2 * f z)
    {ψ : DirichletCharacter ℂ r} (hprim : ψ.IsPrimitive) (hψ : ψ.IsQuadratic)
    (hr : Nat.Coprime N r) (z : ℍ) :
    twistForm f ψ (frickeGL ℝ (N * r ^ 2) • z) =
      c₀ * (r : ℂ) ^ 2 * (z : ℂ) ^ 2 * ψ (-(N : ZMod r)) * twistForm f ψ z := by
  rw [twistForm_apply f hprim hψ, twistForm_apply f hprim hψ,
    birch_fricke f hf hψ (t := ZMod.unitOfCoprime N hr) (by simp) rfl]
  ring

/-- **The Atkin–Li pseudo-eigenvalue at level `N`**: `W_{Nr²}(f ⊗ ψ) = (c₀ ψ(−N)/N) (f ⊗ ψ)` for a
primitive quadratic character `ψ` modulo `r` prime to `N`. -/
theorem normalizedFricke_twistForm (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) {c₀ : ℂ}
    (hf : ∀ z : ℍ, f (frickeGL ℝ N • z) = c₀ * (z : ℂ) ^ 2 * f z)
    {ψ : DirichletCharacter ℂ r} (hprim : ψ.IsPrimitive) (hψ : ψ.IsQuadratic)
    (hr : Nat.Coprime N r) :
    normalizedFrickeOperatorCusp 2 (twistForm f ψ) =
      (c₀ * ψ (-(N : ZMod r)) / N) • twistForm f ψ := by
  apply DFunLike.ext
  intro z
  rw [coe_normalizedFrickeOperatorCusp]
  have hdet : (0 : ℝ) < ((frickeGL ℝ (N * r ^ 2)).det : ℝ) := val_det_frickeGL_pos
  have hσ : UpperHalfPlane.σ (frickeGL ℝ (N * r ^ 2)) = .refl ℝ ℂ := by
    simp only [UpperHalfPlane.σ, hdet, ↓reduceIte]
  have hden : denom (frickeGL ℝ (N * r ^ 2)) z = ((N * r ^ 2 : ℕ) : ℂ) * z := by
    simp [denom]
  have hnorm : atkinLehnerNormalizer (N * r ^ 2) 2 = 1 := by simp [atkinLehnerNormalizer_def]
  have hz : (z : ℂ) ≠ 0 := ne_zero z
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [Pi.smul_apply, hnorm, one_smul, FunLike.coe_smul, Pi.smul_apply, ModularForm.slash_apply,
    twistForm_fricke_apply f hf hprim hψ hr, hσ, hden, val_det_frickeGL]
  simp only [ContinuousAlgEquiv.refl_apply, smul_eq_mul]
  push_cast
  rw [abs_of_nonneg (by positivity)]
  field_simp
  push_cast
  ring

/-- **Odd sign forces a central zero**: if `c₀ ψ(−N) = N` then `L(f ⊗ ψ, 1) = 0`. -/
theorem L_twistForm_one_eq_zero (f : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2) {c₀ : ℂ}
    (hf : ∀ z : ℍ, f (frickeGL ℝ N • z) = c₀ * (z : ℂ) ^ 2 * f z)
    {ψ : DirichletCharacter ℂ r} (hprim : ψ.IsPrimitive) (hψ : ψ.IsQuadratic)
    (hr : Nat.Coprime N r) (h : c₀ * ψ (-(N : ZMod r)) = N) :
    ModularForm.L two_pos (twistForm f ψ) 1 = 0 := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hz := CuspForm.L_eq_zero_of_normalizedFrickeOperatorCusp_eq_smul (twistForm f ψ) two_pos
    (normalizedFricke_twistForm f hf hprim hψ hr)
    (by rw [h, div_self hN0]; simp only [zpow_ofNat, I_sq]; norm_num)
  rwa [show ((2 : ℤ) : ℂ) / 2 = 1 by norm_num] at hz

end Twist

end TauTrack.CentralValue32.FrickeLevel
