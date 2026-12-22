/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.NumberTheory.ModularForms.Basic
public import Mathlib.NumberTheory.ModularForms.NormTrace
public import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Analysis.Calculus.FDeriv.Star
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
public import Backport.Patch.Mathlib.NumberTheory.ModularForms.NormTrace


/-!
Small generic lemmas extending `Mathlib/NumberTheory/ModularForms/Basic.lean` and its slash
actions: the conjugation `σ` is trivial on `SL(2, ℤ)`-matrices — a special case of
`UpperHalfPlane.σ_eq_refl_of_det_pos`, which lives with `σ` itself in
`TauCeti/Analysis/Complex/UpperHalfPlane/MoebiusAction.lean` — the `CuspForm`
cast equation Mathlib does not yet provide (`CuspForm.mcast_apply`), and the weight-`k`
slash action of `-I` (`ModularForm.slash_neg_one`), the source of every parity constraint on
weights and nebentypus characters.

It also records how modular and cusp forms move between two nested groups `Γ' ≤ Γ`. Shrinking
the group is unconditional (Mathlib's `ModularForm.restrict` and `CuspForm.restrict`): slash
invariance restricts, and every cusp of `Γ'` is a cusp of `Γ` (`IsCusp.mono`), so the
boundedness conditions restrict as well.
Enlarging it is not: a `Γ'`-form which happens to be `Γ`-slash invariant is bounded only at the
cusps of `Γ'`, so one needs to know that `Γ` has no further cusps, which
`ModularForm.ofSlashInvariant` takes as its hypothesis. Two arithmetic groups always satisfy it
(`Subgroup.IsArithmetic.isCusp_of_isCusp`: both have the cusps of `SL(2, ℤ)`). Under it the two
constructions are mutually inverse: the image of `M_k(Γ) → M_k(Γ')` is exactly the
`Γ`-invariant part of `M_k(Γ')` (`ModularForm.mem_range_restrictₗ_iff`).
Mathlib's trace enlarges the group by summing translates over coset representatives. When every
element of `Γ` is a product of an element of `Γ' ≤ Γ` and one of `𝒢`, the cosets of `𝒢` in `Γ`
and in `Γ'` correspond, so the trace from `𝒢` to `Γ`, restricted to `Γ'`, is the trace from `𝒢`
to `Γ'` (`CuspForm.restrict_trace`). This is how forms for two non-nested groups are compared.

Translation by a positive-determinant matrix is packaged as the linear map
`ModularForm.translateₗ`. General `GL₂(ℝ)` translation is only semilinear because a
negative-determinant matrix applies complex conjugation, whereas a positive-determinant matrix
acts `ℂ`-linearly.

The first group of lemmas was split out of the diamond-operator development ported from the
AINTLIB `LeanModularForms` project
(<https://github.com/CBirkbeck/AINTLIB/tree/main/projects/LeanModularForms>).

* `CuspForm.restrictₗ`: Mathlib's restriction `CuspForm.restrict` to a subgroup `Γ' ≤ Γ`,
  bundled as a linear map in the same way as Mathlib's `ModularForm.restrictₗ`.
* `ModularForm.ofSlashInvariant`, `CuspForm.ofSlashInvariant`: a `Γ'`-form which is slash
  invariant under a group `Γ` all of whose cusps are cusps of `Γ'`, read as a form for `Γ`.
* `ModularForm.translateₗ`: translation by a positive-determinant element of `GL₂(ℝ)` as a
  `ℂ`-linear map.

* `Matrix.SpecialLinearGroup.slash_mapGL_inv_apply_smul`: the slash by `s⁻¹ ∈ SL(2, ℝ)`, read
  at `s • τ`, is `denom s τ ^ k * f τ`.
* `MDifferentiableAt.slash`: the slash preserves holomorphy at a point.
* `ModularForm.slash_comp_ofComplex_eventuallyEq`: for `det g > 0`, read through
  `UpperHalfPlane.ofComplex`, the slash `f ∣[k] g` is locally the automorphy factor times
  `f ∘ ofComplex` composed with the Möbius transformation.
* `ModularForm.slash_scalar`: a real scalar matrix acts by its scalar to the power `k - 2`
  under the weight-`k` slash action.
* `SlashAction.slash_eq_of_rightCoset_eq`: slashing a `H₁`-invariant element by `x` depends
  only on the right coset `H₁ x`, for any slash action.
* `SlashInvariantFormClass.SL_slash_eq`: a form invariant under the image of `Γ ≤ SL(2, ℤ)`
  is fixed by the slash action of every element of `Γ`.
* `SlashInvariantForm.slash_action_eqn_of_det_pos`: the transformation law
  `f (γ • τ) = |det γ| ^ (1 - k) * denom γ τ ^ k * f τ` for `γ` of positive determinant,
  generalising Mathlib's `slash_action_eqn''`, which assumes `det γ = 1`.
* `slash_zpow_eq_self_of_slash_eq`, `slash_zpow_mul_mul_zpow_eq_smul`: slash
  invariance passes to integer powers, and an eigenvalue law survives multiplication on both
  sides by powers of an invariance.
* `TauCeti.ModularForm.SL_slash_neg`, `TauCeti.ModularForm.SL_slash_zpow_eq_self_of_slash_eq`:
  for `A ∈ SL(2, ℤ)`, `f ∣[k] (-A) = (-1)^k • f ∣[k] A`, and invariance under `A` passes to
  every integer power of `A`.
* `TauCeti.ModularForm.eq_zero_of_slash_neg_one_eq`: in odd weight, a function invariant under the
  slash action of `-1` vanishes.
* `TauCeti.ModularForm.SL_slash_S_slash_S`: `(f ∣[k] S) ∣[k] S = (-1)^k • f`, the action of
  `S² = -I`.
* `Subgroup.IsArithmetic.isCusp_of_isCusp`: any two arithmetic groups have the same cusps.
* `TauCeti.ModularForm.eq_zero_of_eq_const`: a constant slash-invariant form of nonzero weight
  vanishes when its group has finite-index intersection with the modular group.
* `ModularForm.mem_range_restrictₗ_iff`, `CuspForm.mem_range_restrictₗ_iff`: for `Γ' ≤ Γ` with every
  cusp of `Γ` a cusp of `Γ'`, a form for `Γ'` extends to `Γ` exactly when it is `Γ`-slash
  invariant.
* `SlashInvariantForm.restrict_trace`, `ModularForm.restrict_trace`, `CuspForm.restrict_trace`:
  when every element of `Γ` factors as an element of `Γ' ≤ Γ` times an element of `𝒢`, the trace
  from `𝒢` to `Γ` restricts to the trace from `𝒢` to `Γ'`.
-/

public section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane

open scoped Manifold MatrixGroups ModularForm Pointwise

/-- **Every element of `𝒮ℒ` has positive determinant**: it is the image of a matrix of
determinant `1`.

This is the hypothesis the positive-determinant slash lemmas take — `σ_eq_refl_of_det_pos` just
below, and `orderOfVanishingAt_slash` / `orderOfVanishingAt_smul` in
`TauCeti.NumberTheory.ModularForms.Order.OfVanishing` — and every modular call site discharges
it the same way. Keying it on membership in `𝒮ℒ` rather than on
`Matrix.SpecialLinearGroup.mapGL` covers both shapes the call sites come in: a direct image
`mapGL ℝ γ` (via `MonoidHom.mem_range.mpr ⟨γ, rfl⟩`) and an element of the image of a subgroup
`Γ ≤ SL(2, ℤ)` (via `Subgroup.map_le_range`). -/
theorem det_pos_of_mem_slGL {g : GL (Fin 2) ℝ} (hg : g ∈ 𝒮ℒ) :
    0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det := by
  obtain ⟨γ, rfl⟩ := hg
  rw [← Matrix.GeneralLinearGroup.val_det_apply, Matrix.SpecialLinearGroup.det_mapGL]
  exact one_pos

/-- The slash-action conjugation `σ` is the identity for matrices coming from
`SL₂(ℤ)`: their determinant is `1 > 0`, so the `σ` branch picks `ContinuousAlgEquiv.refl ℝ ℂ`.

This keeps `@[simp]` even though `UpperHalfPlane.σ_eq_refl_of_det_pos` is also `@[simp]`: that
one is conditional, and `simp` cannot discharge `0 < (↑(mapGL ℝ s)).det` on its own — the
determinant of a mapped `SL(2, ℤ)` matrix reduces through `GeneralLinearGroup.det`, not through
`Matrix.det` of the entrywise map. So the two do not overlap in practice. -/
@[simp]
lemma σ_mapGL_real_eq_refl (s : SL(2, ℤ)) :
    UpperHalfPlane.σ (mapGL ℝ s) = ContinuousAlgEquiv.refl ℝ ℂ :=
  σ_eq_refl_of_det_pos (det_pos_of_mem_slGL (MonoidHom.mem_range.mpr ⟨s, rfl⟩))

/-! ### Slash invariance under a fixed matrix

Ported from the AINTLIB `LeanModularForms` project (Chris Birkbeck), Apache-2.0, file
`LeanModularForms/Eigenforms/ConductorTheorem.lean` at commit
`2baa76f742bdb4fb8ee323fabba41203bd390e08`
(<https://github.com/CBirkbeck/AINTLIB>): `slash_T_zpow_eq_self_of_slash_T_eq` (:176) and
`conductor_slash_T_conj_eq` (:186). The source states both for powers of `ModularGroup.T` in
`SL(2, ℤ)`; they are recorded here for `GL (Fin 2) ℝ`, which is all their proofs use. -/

/-- The weight-`k` slash action read as a `MulAction` of the opposite group, so that the
generic fixed-point API applies to it. Slashing is a *right* action — `SlashAction.slash_mul`
reverses the order — hence the `ᵐᵒᵖ`. The weight is a parameter rather than a constant, so
this is a `def` introduced by `let` at its one use site rather than an instance. -/
@[instance_reducible]
private noncomputable def slashMulAction (k : ℤ) : MulAction (GL (Fin 2) ℝ)ᵐᵒᵖ (ℍ → ℂ) where
  smul A f := f ∣[k] A.unop
  one_smul f := SlashAction.slash_one k f
  mul_smul A B f := SlashAction.slash_mul k B.unop A.unop f

/-- **Slash invariance passes to every integer power.** If `f ∣[k] A = f` then
`f ∣[k] A ^ j = f` for every `j : ℤ`: `f` is a fixed point of the slash action of `A`, and
`MulAction.mem_fixedBy_zpow` carries a fixed point along every integer power. -/
lemma slash_zpow_eq_self_of_slash_eq (k : ℤ) (f : ℍ → ℂ) {A : GL (Fin 2) ℝ}
    (hf : f ∣[k] A = f) (j : ℤ) : f ∣[k] (A ^ j) = f := by
  let _inst := slashMulAction k
  exact MulAction.mem_fixedBy_zpow (g := MulOpposite.op A) hf j

/-- `CuspForm.mcast` does not change the pointwise values of a cusp form: the `CuspForm`
analogue of Mathlib's `ModularForm.mcast_apply`, which Mathlib does not yet provide. -/
lemma _root_.CuspForm.mcast_apply {a b : ℤ} {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} (h : a = b)
    (f : CuspForm Γ a) (hΓ : Γ' = Γ := by rfl) (z : ℍ) : CuspForm.mcast h f hΓ z = f z := (rfl)

namespace SlashAction

/-- **Slashing a `H₁`-invariant element depends only on the right coset.** If `H₁ x = H₁ y`
then `f ∣[k] x = f ∣[k] y`, because `y = (y x⁻¹) x` with `y x⁻¹ ∈ H₁` and the slash by that
factor is trivial on `f`.

It is used in `HeckeSlash/Independence.lean` to show that Hecke slash sums do not depend on the
choice of right-coset representatives. -/
lemma slash_eq_of_rightCoset_eq {β H A : Type*} [Group H] [AddMonoid A] [SlashAction β H A]
    {H₁ : Subgroup H} (k : β) {f : A} (hf : ∀ γ ∈ H₁, f ∣[k] γ = f) {x y : H}
    (h : MulOpposite.op x • (H₁ : Set H) = MulOpposite.op y • (H₁ : Set H)) :
    f ∣[k] x = f ∣[k] y := by
  have hγ : y * x⁻¹ ∈ H₁ := (rightCoset_eq_iff H₁).mp h
  calc f ∣[k] x = (f ∣[k] (y * x⁻¹)) ∣[k] x := by rw [hf _ hγ]
    _ = f ∣[k] (y * x⁻¹ * x) := (SlashAction.slash_mul k (y * x⁻¹) x f).symm
    _ = f ∣[k] y := by rw [inv_mul_cancel_right]

end SlashAction

namespace TauCeti.ModularForm

variable {k : ℤ} {f : ℍ → ℂ}

/-- Negating a matrix of `SL(2, ℤ)` multiplies its weight-`k` slash action by `(-1)^k`, the
scalar by which the central element `-I` acts. -/
@[simp]
theorem SL_slash_neg (k : ℤ) (f : ℍ → ℂ) (A : SL(2, ℤ)) :
    f ∣[k] (-A) = (-1 : ℂ) ^ k • f ∣[k] A := by
  -- `ModularForm.SL_slash` exposes the image of `-I` in `GL (Fin 2) ℝ` through `toGL ∘ map`,
  -- which is `mapGL` unfolded.
  have hGL : toGL (map (Int.castRingHom ℝ) (-1 : SL(2, ℤ))) = -1 := mapGL_neg_one
  rw [← neg_one_mul, SlashAction.slash_mul, ModularForm.SL_slash f (-1), hGL,
    _root_.ModularForm.slash_neg_one]
  -- Mathlib states the `-I` law with the constant function `(-1) ^ k`; as a scalar it is `•`.
  exact ModularForm.SL_smul_slash k A f ((-1 : ℂ) ^ k)

/-- Invariance under an element of `SL(2, ℤ)` passes to all its integer powers: the
`SL(2, ℤ)` form of `slash_zpow_eq_self_of_slash_eq`. -/
theorem SL_slash_zpow_eq_self_of_slash_eq {A : SL(2, ℤ)} (hA : f ∣[k] A = f) (j : ℤ) :
    f ∣[k] (A ^ j) = f := by
  have hGL : toGL (map (Int.castRingHom ℝ) (A ^ j)) = toGL (map (Int.castRingHom ℝ) A) ^ j :=
    map_zpow (mapGL ℝ) A j
  rw [ModularForm.SL_slash] at hA ⊢
  rw [hGL]
  exact slash_zpow_eq_self_of_slash_eq k f hA j

end TauCeti.ModularForm

/-- **The weight-`k` slash formula at a positive-determinant matrix**, free of the `σ` twist:

`f ∣[k] g = fun τ ↦ f (g • τ) * |det g| ^ (k - 1) * denom g τ ^ (-k)`.

Mathlib's `ModularForm.slash_def` carries `σ g` around the value of `f`, which is complex
conjugation on the negative-determinant branch. `ModularForm.SL_slash_def` drops it because
`det = 1`; here positivity alone is what does it. -/
theorem _root_.ModularForm.slash_def_of_det_pos (k : ℤ) {g : GL (Fin 2) ℝ}
    (hg : 0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det) (f : ℍ → ℂ) :
    f ∣[k] g = fun τ ↦ f (g • τ) * |(g.det : ℝ)| ^ (k - 1) * denom g τ ^ (-k) := by
  rw [ModularForm.slash_def, σ_eq_refl_of_det_pos hg]
  rfl

/-- The pointwise form of `ModularForm.slash_def_of_det_pos`, matching
`ModularForm.SL_slash_apply`. -/
theorem _root_.ModularForm.slash_apply_of_det_pos (k : ℤ) {g : GL (Fin 2) ℝ}
    (hg : 0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det) (f : ℍ → ℂ) (τ : ℍ) :
    (f ∣[k] g) τ = f (g • τ) * |(g.det : ℝ)| ^ (k - 1) * denom g τ ^ (-k) :=
  congrFun (ModularForm.slash_def_of_det_pos k hg f) τ

/-- **Scalars pass through the slash of a positive-determinant matrix.** Mathlib's
`ModularForm.smul_slash` carries the twist `σ A c`, which is complex conjugation when the
determinant is negative, so scalars do not commute past a general slash. On the positive branch
they do.

This is what makes a Hecke operator `ℂ`-linear: it is a sum of slashes by representatives of
positive determinant. The scalar generality matches `ModularForm.SL_smul_slash`. -/
@[simp]
theorem _root_.ModularForm.smul_slash_of_det_pos {α : Type*} [SMul α ℂ] [IsScalarTower α ℂ ℂ]
    (k : ℤ) {g : GL (Fin 2) ℝ} (hg : 0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det) (f : ℍ → ℂ)
    (c : α) : (c • f) ∣[k] g = c • f ∣[k] g := by
  ext τ : 1
  simp [ModularForm.slash_apply_of_det_pos k hg, smul_mul_assoc]

/-- A real scalar matrix acts trivially on the upper half-plane, and its weight-`k`
slash is multiplication by the scalar to the power `k - 2`.

The calculation generalizes AINTLIB's `slash_diag_scalar` (Chris Birkbeck, Apache-2.0), in
`LeanModularForms/HeckeRIngs/GL2/Unified/NebentypusHeckeRingHom.lean` at commit
`2baa76f742bdb4fb8ee323fabba41203bd390e08`. -/
@[simp]
theorem _root_.ModularForm.slash_scalar (k : ℤ) (u : ℝˣ) (f : ℍ → ℂ) :
    f ∣[k] Matrix.GeneralLinearGroup.scalar (Fin 2) u =
      ((u : ℝ) : ℂ) ^ (k - 2) • f := by
  have hdet : ((Matrix.GeneralLinearGroup.scalar (Fin 2) u).det : ℝ) = (u : ℝ) ^ 2 := by
    rw [Matrix.GeneralLinearGroup.det_scalar]
    simp
  have hdetpos : 0 < ((Matrix.GeneralLinearGroup.scalar (Fin 2) u).det : ℝ) := by
    rw [hdet]
    exact (sq_nonneg _).lt_of_ne' (pow_ne_zero 2 u.ne_zero)
  ext z
  rw [ModularForm.slash_apply_of_det_pos k hdetpos, UpperHalfPlane.glScalar_smul,
    UpperHalfPlane.denom_scalar, hdet, abs_of_nonneg (sq_nonneg (u : ℝ))]
  push_cast
  rw [← zpow_natCast (((u : ℝ) : ℂ)) 2, ← _root_.zpow_mul]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_assoc, ← zpow_add₀ (by exact_mod_cast u.ne_zero), mul_comm]
  congr 1
  ring_nf

/-- A form invariant under the image in `GL(2, ℝ)` of a subgroup `Γ ≤ SL(2, ℤ)` is fixed by
the weight-`k` slash action of every element of `Γ` — the invariance condition read back at
the `SL₂(ℤ)` level, where congruence subgroups are given. -/
theorem _root_.SlashInvariantFormClass.SL_slash_eq {F : Type*} [FunLike F ℍ ℂ] {k : ℤ}
    {Γ : Subgroup SL(2, ℤ)} [SlashInvariantFormClass F (Γ.map (mapGL ℝ)) k] (f : F)
    (γ : SL(2, ℤ)) (hγ : γ ∈ Γ) : ⇑f ∣[k] γ = ⇑f := by
  rw [ModularForm.SL_slash]
  exact SlashInvariantFormClass.slash_action_eq f _ ⟨γ, hγ, rfl⟩

/-! ### Translation by positive-determinant matrices -/

namespace ModularForm

variable {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}

/-- Translation by `g ∈ GL₂(ℝ)` with `0 < det g` as a linear map on modular forms. -/
noncomputable def translateₗ [Γ.HasDetOne] (g : GL (Fin 2) ℝ) (hg : 0 < g.det.val) :
    ModularForm Γ k →ₗ[ℂ] ModularForm (ConjAct.toConjAct g⁻¹ • Γ) k where
  toFun f := translate f g
  map_add' f f' := by
    ext z
    -- `translate` is sealed; pass to the underlying slash action, whose additivity is public.
    change ((⇑(f + f') : ℍ → ℂ) ∣[k] g) z =
      (((⇑f : ℍ → ℂ) ∣[k] g) + ((⇑f' : ℍ → ℂ) ∣[k] g)) z
    rw [FunLike.coe_add, SlashAction.add_slash]
  map_smul' c f := by
    ext z
    -- As above; scalars commute with the slash since `0 < det g`.
    change ((⇑(c • f) : ℍ → ℂ) ∣[k] g) z = (c • ((⇑f : ℍ → ℂ) ∣[k] g)) z
    rw [FunLike.coe_smul, ModularForm.smul_slash_of_det_pos k hg]

lemma translateₗ_apply [Γ.HasDetOne] (g : GL (Fin 2) ℝ) (hg : 0 < g.det.val)
    (f : ModularForm Γ k) :
    translateₗ g hg f = translate f g := (rfl)

end ModularForm

/-! ### Changing the invariance group

Throughout, `Γ' ≤ Γ` are subgroups of `GL(2, ℝ)`.
-/

section ChangeGroup

variable {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}

-- The two `ofSlashInvariant` constructions below are deliberately not `@[expose]`, so their
-- characteristic lemmas are written `(rfl)` rather than `rfl`: the parentheses opt out of
-- exporting the definitional equality, which downstream modules do not need and which those
-- lemmas themselves replace.

/-- Two arithmetic subgroups of `GL(2, ℝ)` have the same cusps, namely those of `SL(2, ℤ)`.
This is the standard way to supply the cusp hypothesis of `ModularForm.ofSlashInvariant`. -/
lemma _root_.Subgroup.IsArithmetic.isCusp_of_isCusp [Γ.IsArithmetic] [Γ'.IsArithmetic]
    (c : OnePoint ℝ) (hc : IsCusp c Γ) : IsCusp c Γ' :=
  (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z Γ').mpr
    ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z Γ).mp hc)

namespace ModularForm

/-- A modular form for `Γ'` which is slash invariant under a group `Γ` every cusp of which is a
cusp of `Γ'` is a modular form for `Γ`. The hypothesis `hc` on cusps is what makes this
legitimate: without it, enlarging the invariance group can create cusps at which nothing is
known. Two arithmetic groups always satisfy it
(`Subgroup.IsArithmetic.isCusp_of_isCusp`). -/
def ofSlashInvariant (hc : ∀ c, IsCusp c Γ → IsCusp c Γ') (f : ModularForm Γ' k)
    (hf : ∀ γ ∈ Γ, ⇑f ∣[k] γ = ⇑f) : ModularForm Γ k where
  toFun := f
  slash_action_eq' := hf
  holo' := f.holo'
  bdd_at_cusps' hc' := f.bdd_at_cusps' (hc _ hc')

@[simp]
lemma coe_ofSlashInvariant (hc : ∀ c, IsCusp c Γ → IsCusp c Γ') (f : ModularForm Γ' k)
    (hf : ∀ γ ∈ Γ, ⇑f ∣[k] γ = ⇑f) : ⇑(ofSlashInvariant hc f hf) = ⇑f := (rfl)

variable (Γ) in
/-- Mathlib's trace `ModularForm.trace` from `Γ'` to a group `Γ` in which `Γ'` has finite relative
index, as a `ℂ`-linear map. -/
noncomputable def traceₗ [Γ.HasDetOne] [Γ'.HasDetOne] [Γ'.IsFiniteRelIndex Γ] :
    ModularForm Γ' k →ₗ[ℂ] ModularForm Γ k where
  toFun f := ModularForm.trace Γ f
  map_add' f g := by
    let _ := Fintype.ofFinite (Γ ⧸ Γ'.subgroupOf Γ)
    apply DFunLike.coe_injective
    rw [FunLike.coe_add, coe_trace, coe_trace, coe_trace, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    induction q using QuotientGroup.induction_on' with
    | H h => rw [SlashInvariantForm.quotientFunc_mk, SlashInvariantForm.quotientFunc_mk,
        SlashInvariantForm.quotientFunc_mk, FunLike.coe_add, SlashAction.add_slash]
  map_smul' c f := by
    let _ := Fintype.ofFinite (Γ ⧸ Γ'.subgroupOf Γ)
    apply DFunLike.coe_injective
    rw [FunLike.coe_smul, coe_trace, coe_trace, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    induction q using QuotientGroup.induction_on' with
    | H h =>
      have hdet : 0 < ((h.val⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det := by
        rw [← Matrix.GeneralLinearGroup.val_det_apply,
          Subgroup.HasDetOne.det_eq (inv_mem h.property), Units.val_one]
        exact one_pos
      rw [SlashInvariantForm.quotientFunc_mk, SlashInvariantForm.quotientFunc_mk,
        FunLike.coe_smul, ModularForm.smul_slash_of_det_pos k hdet]

end ModularForm

namespace CuspForm


/-- A cusp form for `Γ'` which is slash invariant under a group `Γ` every cusp of which is a
cusp of `Γ'` is a cusp form for `Γ`; see `ModularForm.ofSlashInvariant` for why the cusp
hypothesis is needed. -/
def ofSlashInvariant (hc : ∀ c, IsCusp c Γ → IsCusp c Γ') (f : CuspForm Γ' k)
    (hf : ∀ γ ∈ Γ, ⇑f ∣[k] γ = ⇑f) : CuspForm Γ k where
  toFun := f
  slash_action_eq' := hf
  holo' := f.holo'
  zero_at_cusps' hc' := f.zero_at_cusps' (hc _ hc')

@[simp]
lemma coe_ofSlashInvariant (hc : ∀ c, IsCusp c Γ → IsCusp c Γ') (f : CuspForm Γ' k)
    (hf : ∀ γ ∈ Γ, ⇑f ∣[k] γ = ⇑f) : ⇑(ofSlashInvariant hc f hf) = ⇑f := (rfl)

end CuspForm

/-! ### Restricting a trace along a factorization -/

section RestrictTrace

variable {𝒢 : Subgroup (GL (Fin 2) ℝ)} [𝒢.IsFiniteRelIndex Γ] [𝒢.IsFiniteRelIndex Γ']

end RestrictTrace

end ChangeGroup

/-! ### Constant forms at nonzero weight -/

namespace TauCeti.ModularForm

open ModularGroup

variable {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}

end TauCeti.ModularForm
