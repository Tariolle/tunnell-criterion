/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.NumberTheory.ModularForms.Bounds
public import TauCeti.NumberTheory.Modular
public import Backport.Patch.Mathlib.Analysis.Normed.Lp.LpEquiv
public import Backport.Patch.Mathlib.Data.Fin.Tuple.Sort
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.Rank
public import Backport.Patch.Mathlib.NumberTheory.ModularForms.NormTrace


/-!
The **Petersson inner product**
$$\langle f, g \rangle = \int_D \overline{f(\tau)} \, g(\tau) \, (\operatorname{Im}\tau)^k
\, d\mu(\tau)$$
of two functions on the upper half-plane, integrated over a set `D` — in applications a
fundamental domain — against
Mathlib's invariant measure `volume : Measure ℍ` (`dx dy / y²`,
`Mathlib/Analysis/Complex/UpperHalfPlane/Measure.lean`), with the integrand
`petersson k f g` from `Mathlib/NumberTheory/ModularForms/Petersson.lean`.

* `UpperHalfPlane.peterssonInner`: the set integral of the Petersson integrand over an
  arbitrary `D : Set ℍ` — a sesquilinear pairing on classes of functions whose integrands
  are integrable over `D`; positive definiteness is a separate result of the
  level-one-domain specialization (`CuspForm.peterssonInnerFd_definite`).
* `CuspForm.peterssonInnerFd`: the level-one-domain pairing of two cusp forms (over `𝒟`,
  whatever the level).
* `CuspForm.peterssonInnerCore`: for arithmetic levels, the pairing bundled as an
  `InnerProductSpace.Core` on `S_k(Γ)`.

* `UpperHalfPlane.peterssonInner_conj_symm`: Hermitian symmetry.
* `UpperHalfPlane.petersson_smul_of_mem` and `UpperHalfPlane.petersson_psl_smul_of_mem`: the
  integrand is invariant under `Γ`, and under the image of `Γ` in `PSL(2, ℤ)` that actually acts.
* `UpperHalfPlane.peterssonInner_eq_of_isFundamentalDomain`: the pairing is the same over any two
  fundamental domains for that image — "the" Petersson product does not depend on the domain.
* `UpperHalfPlane.integrableOn_petersson_fd_left`: integrability of the Petersson integrand of a
  cusp form against a modular form over the standard fundamental domain.
* `UpperHalfPlane.integrableOn_petersson_slash_left` and
  `UpperHalfPlane.integrableOn_petersson_slash_right`: the same for forms slashed by `SL₂(ℤ)`
  when either argument is cuspidal.
* `UpperHalfPlane.integrableOn_petersson_sl_smul_fd_left` and
  `UpperHalfPlane.integrableOn_petersson_sl_smul_fd_right`: integrability over every
  `SL(2, ℤ)`-translate of the standard fundamental domain when either argument is cuspidal.
* `UpperHalfPlane.integrableOn_petersson_of_measure_lt_top`: integrability over any set of finite
  measure, for any measure, for two cusp forms of *unrelated* arithmetic groups. This is the shape
  a Hecke operator's summands present, where no single bound covers the pair.
* `UpperHalfPlane.integrableOn_petersson_slash_left_of_measure_lt_top` and
  `UpperHalfPlane.integrableOn_petersson_slash_right_of_measure_lt_top`: its specializations to
  one argument slashed by a `GL(2, ℝ)` element whose conjugate of the group is again arithmetic.
* `UpperHalfPlane.peterssonInner_self_eq_ofReal`, `peterssonInner_self_re_nonneg`: the
  self-pairing of any function is the real integral of `‖h τ‖² (Im τ)^k`, hence nonnegative
  over any domain.
* `UpperHalfPlane.petersson_zero_weight`: at weight `0` the integrand of `f` and `g` is
  `g * conj f`.
* `UpperHalfPlane.eq_zero_on_fd_of_peterssonInner_self_eq_zero`: definiteness on the
  fundamental domain, for any continuous function with integrable self-integrand.

The pairing is parameterized by an arbitrary `D : Set ℍ` rather than fixing a subgroup;
for `SL₂(ℤ)` use `D = ModularGroup.fd`, and for a congruence subgroup a union of
translates of `𝒟`. The topology of `𝒟`/`𝒟ᵒ` comes from
`Mathlib/NumberTheory/Modular.lean`, and its measure theory (finite volume, null frontier,
`𝒟`-vs-`𝒟ᵒ` integration) from `TauCeti/NumberTheory/Modular.lean`.

Ported from the AINTLIB `LeanModularForms` project's
`LeanModularForms/Modularforms/PeterssonInnerProduct.lean` (Chris Birkbeck), rewritten to
consume Mathlib's `MeasureSpace ℍ` instance instead of constructing the hyperbolic measure.

* Diamond–Shurman, *A first course in modular forms*, §5.4
* Miyake, *Modular forms*, §2.5
* The AINTLIB `LeanModularForms` project,
  <https://github.com/CBirkbeck/AINTLIB/tree/main/projects/LeanModularForms>
  (`Modularforms/PeterssonInnerProduct.lean`)
* AINTLIB again, at commit `6d87d596a5372d5b122c47b7082d4c3afa9b7c3b`, Apache-2.0, for
  `peterssonInner_sum_left` and `peterssonInner_sum_right`:
  `HeckeRIngs/GL2/AdjointTheory/SummandAdjoint.lean` (`peterssonInner_add_left`, :222;
  `peterssonInner_T_p_family_sum_slashes_eq_aggregate_of_integrable`, :620); and for the
  finite-measure integrability results `integrableOn_petersson_of_measure_lt_top` and its two
  slash specializations: `HeckeRIngs/GL2/AdjointTheory/DeltaBSystem.lean`
  (`integrableOn_petersson_cuspform_slash_glMap_of_finiteMeasure`, :397).
-/

public section

noncomputable section

open MeasureTheory Measure UpperHalfPlane ModularGroup Complex Set ENNReal
open Matrix.SpecialLinearGroup

open scoped ComplexConjugate MatrixGroups ModularForm NNReal Pointwise

namespace UpperHalfPlane

/-- The Petersson pairing of two functions `f, g : ℍ → ℂ` of weight `k`, integrated over
an arbitrary set `D` (in applications, a fundamental domain) with respect to the
invariant measure.

The integrand is `conj(f(τ)) · g(τ) · (Im τ)^k`, which equals
`petersson k f g τ` from `Mathlib.NumberTheory.ModularForms.Petersson`. -/
def peterssonInner (k : ℤ) (D : Set ℍ) (f g : ℍ → ℂ) : ℂ :=
  ∫ τ in D, petersson k f g τ

/-- The pairing depends on the domain only up to null sets: congruent domains give equal
pairings, with no unfolding to the underlying set integral. -/
theorem peterssonInner_congr_set {k : ℤ} {D D' : Set ℍ} (h : D =ᶠ[MeasureTheory.ae volume] D')
    (f g : ℍ → ℂ) : peterssonInner k D f g = peterssonInner k D' f g :=
  MeasureTheory.setIntegral_congr_set h

/-- **The Petersson integrand is invariant under the group its arguments are modular for.**
This is pointwise, and no change of variables is involved: `conj (f τ)` and `f' τ` each pick up
the automorphy factor of `γ`, and their product cancels against the transformation of the weight
`im τ ^ k`, which `UpperHalfPlane.petersson_slash_SL` records. So `petersson k f f'` is a genuine
function on the quotient `Γ \ ℍ`.

Not `@[simp]`: the left-hand side is not in simp normal form, since `ModularGroup.sl_moeb`
rewrites `γ • τ` into the `GL(2, ℝ)` action of `γ`'s image. The `PSL(2, ℤ)` form below carries the
attribute instead, and it is the one simp can use. -/
theorem petersson_smul_of_mem {F F' : Type*} [FunLike F ℍ ℂ] [FunLike F' ℍ ℂ] (k : ℤ)
    {Γ : Subgroup SL(2, ℤ)} [SlashInvariantFormClass F (Γ.map (mapGL ℝ)) k]
    [SlashInvariantFormClass F' (Γ.map (mapGL ℝ)) k] (f : F) (f' : F') {γ : SL(2, ℤ)}
    (hγ : γ ∈ Γ) (τ : ℍ) :
    petersson k ⇑f ⇑f' (γ • τ) = petersson k ⇑f ⇑f' τ := by
  -- `ModularForm.SL_slash` is `rfl`, so the `SL(2, ℤ)`-slash *is* the `GL(2, ℝ)`-slash of the
  -- image; the two are defeq but not syntactically equal, so these are `exact`s and not `rw`s.
  have hf : ⇑f ∣[k] γ = ⇑f :=
    SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ hγ)
  have hf' : ⇑f' ∣[k] γ = ⇑f' :=
    SlashInvariantFormClass.slash_action_eq f' _ (Subgroup.mem_map_of_mem _ hγ)
  rw [← petersson_slash_SL k ⇑f ⇑f' γ τ, hf, hf']

/-- **The Petersson integrand is invariant under the image of `Γ` in `PSL(2, ℤ)`**, which is
the group that actually acts: `±I` acts trivially on `ℍ`. This is the hypothesis
`MeasureTheory.IsFundamentalDomain.setIntegral_eq` asks for. -/
@[simp]
theorem petersson_psl_smul_of_mem {F F' : Type*} [FunLike F ℍ ℂ] [FunLike F' ℍ ℂ] (k : ℤ)
    {Γ : Subgroup SL(2, ℤ)} [SlashInvariantFormClass F (Γ.map (mapGL ℝ)) k]
    [SlashInvariantFormClass F' (Γ.map (mapGL ℝ)) k] (f : F) (f' : F')
    (g : Γ.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))) (τ : ℍ) :
    petersson k ⇑f ⇑f' ((g : PSL(2, ℤ)) • τ) = petersson k ⇑f ⇑f' τ := by
  obtain ⟨γ, hγ, hg⟩ := g.property
  rw [← hg]
  exact petersson_smul_of_mem k f f' hγ τ

/-- **The Petersson pairing does not depend on the fundamental domain.** Any two fundamental
domains for the image of `Γ` in `PSL(2, ℤ)` give the same pairing of two forms modular for `Γ`,
because the integrand is constant on `Γ`-orbits (`petersson_psl_smul_of_mem`).

Together with a proof that a particular set *is* a fundamental domain — for the union of
translates of `𝒟ᵒ` that the coset sum produces, `ModularGroup.isFundamentalDomain_fdo` and its
subgroup form — this is what makes "the" Petersson product well defined. -/
theorem peterssonInner_eq_of_isFundamentalDomain {F F' : Type*} [FunLike F ℍ ℂ] [FunLike F' ℍ ℂ]
    (k : ℤ) {Γ : Subgroup SL(2, ℤ)} [SlashInvariantFormClass F (Γ.map (mapGL ℝ)) k]
    [SlashInvariantFormClass F' (Γ.map (mapGL ℝ)) k] (f : F) (f' : F') {S T : Set ℍ}
    (hS : MeasureTheory.IsFundamentalDomain
      (Γ.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))) S volume)
    (hT : MeasureTheory.IsFundamentalDomain
      (Γ.map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))) T volume) :
    peterssonInner k S ⇑f ⇑f' = peterssonInner k T ⇑f ⇑f' :=
  hS.setIntegral_eq hT fun g τ ↦ petersson_psl_smul_of_mem k f f' g τ

/-- Unfolding: the pairing over `D` is the integral of the Petersson integrand over `D`. -/
theorem peterssonInner_def (k : ℤ) (D : Set ℍ) (f g : ℍ → ℂ) :
    peterssonInner k D f g = ∫ τ in D, petersson k f g τ := (rfl)

/-- The pairing with zero on the right vanishes. -/
@[simp]
theorem peterssonInner_zero_right (k : ℤ) (D : Set ℍ) (f : ℍ → ℂ) :
    peterssonInner k D f 0 = 0 := by
  simp [peterssonInner, petersson]

/-! ### Integrability of a one-sided slash, over any set of finite measure -/

/-- The Petersson integrand of a slashed cusp form and modular form is integrable over `𝒟`:
slashing by an element of `SL₂(ℤ)` moves the integrand along the action, where the cusp-form
bound still applies. -/
theorem integrableOn_petersson_slash_left {F F' : Type*} [FunLike F ℍ ℂ] [FunLike F' ℍ ℂ]
    (k : ℤ) (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic]
    [CuspFormClass F Γ k] [ModularFormClass F' Γ k]
    (f : F) (f' : F') (δ : SL(2, ℤ)) :
    IntegrableOn (fun τ ↦ petersson k (⇑f ∣[k] δ) (⇑f' ∣[k] δ) τ) fd (volume : Measure ℍ) := by
  obtain ⟨C, hC⟩ := CuspFormClass.petersson_bounded_left k Γ f f'
  have hslash : (fun τ ↦ petersson k (⇑f ∣[k] δ) (⇑f' ∣[k] δ) τ) =
      fun τ ↦ petersson k (⇑f) (⇑f') (δ • τ) :=
    funext fun τ ↦ petersson_slash_SL k _ _ δ τ
  rw [hslash]
  -- the `SL(2, ℤ)` action on `ℍ` is the `GL(2, ℝ)` action along `mapGL`, where the
  -- continuity instance lives
  have hsmul : Continuous fun τ : ℍ ↦ δ • τ := by
    simp only [MulAction.compHom_smul_def]
    exact continuous_const_smul (mapGL ℝ δ)
  exact IntegrableOn.of_bound ModularGroup.volume_fd_lt_top
    ((petersson_continuous k (ModularFormClass.continuous f)
      (ModularFormClass.continuous f')).comp hsmul |>.aestronglyMeasurable.restrict)
    C (ae_of_all _ fun τ ↦ hC (δ • τ))

/-- **The Petersson integrand of a cusp form and a modular form is integrable over every
`SL(2, ℤ)`-translate of `𝒟`.** Transporting the integral back to `𝒟` turns the integrand into
that of the simultaneously slashed pair, where the cusp-form bound applies. -/
theorem integrableOn_petersson_sl_smul_fd_left {F F' : Type*} [FunLike F ℍ ℂ]
    [FunLike F' ℍ ℂ] (k : ℤ) (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic]
    [CuspFormClass F Γ k] [ModularFormClass F' Γ k]
    (f : F) (f' : F') (γ : SL(2, ℤ)) :
    IntegrableOn (petersson k ⇑f ⇑f') (γ • fd) volume := by
  rw [ModularGroup.sl_smul_set, ← Set.image_smul,
    (measurePreserving_smul (γ : GL (Fin 2) ℝ) volume).integrableOn_image
      (measurableEmbedding_const_smul (γ : GL (Fin 2) ℝ))]
  refine (integrableOn_petersson_slash_left k Γ f f' γ).congr_fun (fun τ _ ↦ ?_)
    isClosed_fd.measurableSet
  simp only [Function.comp_apply, petersson_slash_SL, ModularGroup.sl_moeb]

/-- Additivity in the second argument. -/
theorem peterssonInner_add_right (k : ℤ) (D : Set ℍ) (f g₁ g₂ : ℍ → ℂ)
    (hg₁ : IntegrableOn (fun τ ↦ petersson k f g₁ τ) D (volume : Measure ℍ))
    (hg₂ : IntegrableOn (fun τ ↦ petersson k f g₂ τ) D (volume : Measure ℍ)) :
    peterssonInner k D f (g₁ + g₂) = peterssonInner k D f g₁ + peterssonInner k D f g₂ := by
  simp only [peterssonInner]
  rw [← integral_add hg₁ hg₂]
  exact integral_congr_ae (ae_of_all _ fun τ ↦ by
    simp only [petersson, Pi.add_apply]
    ring)

/-- **Additivity over a finite family in the first argument.** The `add_left` case iterated;
the hypothesis is integrability of each summand's integrand, exactly as there. -/
theorem peterssonInner_sum_left (k : ℤ) (D : Set ℍ) {ι : Type*} (s : Finset ι)
    (f : ι → ℍ → ℂ) (g : ℍ → ℂ)
    (hf : ∀ i ∈ s, IntegrableOn (fun τ ↦ petersson k (f i) g τ) D (volume : Measure ℍ)) :
    peterssonInner k D (∑ i ∈ s, f i) g = ∑ i ∈ s, peterssonInner k D (f i) g := by
  simp only [peterssonInner]
  rw [← integral_finsetSum s hf]
  exact integral_congr_ae (ae_of_all _ fun τ ↦ by
    simp only [petersson, Finset.sum_apply, _root_.map_sum, Finset.sum_mul])

/-- **Additivity over a finite family in the second argument**, the mirror of
`peterssonInner_sum_left`. -/
theorem peterssonInner_sum_right (k : ℤ) (D : Set ℍ) {ι : Type*} (s : Finset ι)
    (f : ℍ → ℂ) (g : ι → ℍ → ℂ)
    (hg : ∀ i ∈ s, IntegrableOn (fun τ ↦ petersson k f (g i) τ) D (volume : Measure ℍ)) :
    peterssonInner k D f (∑ i ∈ s, g i) = ∑ i ∈ s, peterssonInner k D f (g i) := by
  simp only [peterssonInner]
  rw [← integral_finsetSum s hg]
  exact integral_congr_ae (ae_of_all _ fun τ ↦ by
    simp only [petersson, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul])

/-- Scalar multiplication in the second argument. -/
@[simp]
theorem peterssonInner_smul_right (k : ℤ) (D : Set ℍ) (c : ℂ) (f g : ℍ → ℂ) :
    peterssonInner k D f (c • g) = c * peterssonInner k D f g := by
  simp only [peterssonInner]
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun τ ↦ by
    simp only [petersson, Pi.smul_apply, smul_eq_mul]
    ring)

/-- Conjugate-scalar multiplication in the left argument. -/
@[simp]
theorem peterssonInner_smul_left (k : ℤ) (D : Set ℍ) (c : ℂ) (f g : ℍ → ℂ) :
    peterssonInner k D (c • f) g = conj c * peterssonInner k D f g := by
  simp only [peterssonInner]
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun τ ↦ by
    simp only [petersson, Pi.smul_apply, smul_eq_mul, map_mul]
    ring)

end UpperHalfPlane

namespace CuspForm

open UpperHalfPlane

variable {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}

section HasDetOne

variable [Γ.HasDetOne]

end HasDetOne

section IsArithmetic

variable [Γ.IsArithmetic]

end IsArithmetic

end CuspForm
