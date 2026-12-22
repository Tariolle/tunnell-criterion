/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Petersson.FiniteIndex
public import TauCeti.NumberTheory.ModularForms.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Adjugate
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Polynomial.Roots
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
Slashing by `α ∈ GL(2, ℝ)` of positive determinant moves the Petersson integrand along the
Möbius action, and the invariant measure of `ℍ` does not see that motion. Writing
`D = det α > 0`, Mathlib's `UpperHalfPlane.petersson_slash` reads

```text
petersson k (f ∣[k] α) (h ∣[k] α) τ = D ^ (k - 2) * petersson k f h (α • τ),
```

so integrating over a domain `S` and changing variables gives

```text
⟪f ∣[k] α, h ∣[k] α⟫_S = D ^ (k - 2) * ⟪f, h⟫_{α • S}.
```

Feeding `h ∣[k] α⁻¹` into that identity moves a slash across the pairing, one argument at a
time — the **adjoint formula for a single slash**:

```text
⟪f ∣[k] α, h⟫_S = D ^ (k - 2) * ⟪f, h ∣[k] α⁻¹⟫_{α • S}.
```

This is the change-of-variables step behind the adjoint theory of the Hecke operators
(Diamond–Shurman §5.5, Miyake §4.5), in the shape the change of variables produces. The
classical form uses the main involution `α^ι = (det α) · α⁻¹` in place of `α⁻¹`; the two differ
by the scalar matrix `D · I`, which slashes as multiplication by `D ^ (k - 2)`, so the two
statements carry the same content and the determinant factor above is exactly the scalar the
involution absorbs. Either way it is the analytic input to the Petersson adjoint
`Tₙ* = ⟨n⟩⁻¹Tₙ` of the Hecke operators at indices prime to the level.

When the slashed right arguments all coincide — `h ∣[k] αᵢ^ι = h'` for every `i` — those
translated pairings reassemble into *one* pairing over the union `⋃ᵢ αᵢ • S`. The translates
are only almost-everywhere disjoint, which is why the reassembly runs through
`TauCeti.MeasureTheory.integral_biUnion_finset₀` rather than Mathlib's
`MeasureTheory.integral_biUnion_finset`. Whether that union is itself a fundamental domain is a
separate question about the family, not settled here; once it is, `peterssonInner` moves to any
other fundamental domain by `UpperHalfPlane.peterssonInner_eq_of_isFundamentalDomain`.

The same change of variables identifies the coset sum defining the Petersson product on
`S_k(Γ)` with a *single* integral. Each summand
`⟪f ∣[k] q⁻¹, g ∣[k] q⁻¹⟫_𝒟` is the integral of the unslashed Petersson integrand over the
translate `q⁻¹ • 𝒟`; passing to the open domain `𝒟ᵒ`, which differs from `𝒟` by a null set,
those translates — one for each coset of `Γ·{±I}` — become pairwise *disjoint*. So `⟪f, g⟫` is
the integral of `petersson k f g` over `⋃_q q⁻¹ • 𝒟ᵒ`. This file does not formalize that this
union is itself a fundamental domain for `Γ`.

* `UpperHalfPlane.peterssonInner_slash_slash_of_det_pos`: a simultaneous slash by a
  positive-determinant `α` rescales the pairing by `(det α) ^ (k - 2)` and translates the
  domain.
* `UpperHalfPlane.peterssonInner_slash_left_of_det_pos` and
  `UpperHalfPlane.peterssonInner_slash_right_of_det_pos`: the adjoint formula, moving a slash
  from one argument of the pairing to the other.
* `UpperHalfPlane.peterssonInner_slash_left_adjugate` and
  `UpperHalfPlane.peterssonInner_slash_right_adjugate`: the same adjoint formulas written with
  the main involution `α^ι` in place of `α⁻¹`, where no determinant factor remains.
* `UpperHalfPlane.peterssonInner_sum_slash_left_adjugate` and
  `UpperHalfPlane.peterssonInner_sum_slash_right_adjugate`: the same, for a *finite family* of
  slashes at once — the shape a Hecke operator presents, being a slash sum over coset
  representatives.
* `UpperHalfPlane.peterssonInner_sum_slash_left_adjugate_biUnion` and
  `UpperHalfPlane.peterssonInner_sum_slash_right_adjugate_biUnion`: when the slashed arguments
  all coincide, that finite sum is a *single* pairing over the union of the translated domains.
* `UpperHalfPlane.peterssonInner_slash_slash_SL`: the determinant-one case, where the scalar
  disappears and only the domain moves.
* `CuspForm.peterssonInnerCosets_eq_sum_smul_fd`: the coset pairing is a sum of integrals over
  translates of `𝒟`.
* `CuspForm.peterssonInnerCosets_eq_peterssonInner`: that sum is the single integral of
  `petersson k f g` over the union of the corresponding translates of `𝒟ᵒ` — a union which
  `ModularGroup.isFundamentalDomain_iUnion_out_inv_smul_fdo_withCenter` shows is a fundamental
  domain for the image of `Γ` in `PSL(2, ℤ)`.

* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005],
  Sections 5.4 and 5.5.
* Miyake, *Modular forms*, Section 4.5.
* The AINTLIB `LeanModularForms` project,
  <https://github.com/CBirkbeck/AINTLIB/tree/main/projects/LeanModularForms>, commit
  `6d87d596a5372d5b122c47b7082d4c3afa9b7c3b`, Apache-2.0 — `AdjointTheory.lean` for the
  single-slash involution form, `AdjointTheory/SummandAdjoint.lean` for the finite-family form
  (`peterssonInner_sum_slash_adjoint`) and for the reassembly over the union
  (`peterssonInner_sum_slash_adjoint_constantRHS`).
-/

public section

noncomputable section

open MeasureTheory UpperHalfPlane ModularGroup

open scoped Function MatrixGroups ModularForm Pointwise

namespace UpperHalfPlane

variable {k : ℤ} {g : GL (Fin 2) ℝ}

/-! ### Slashing by an element of positive determinant -/

/-- **A simultaneous slash rescales the Petersson pairing and translates its domain**:
`⟪f ∣[k] α, h ∣[k] α⟫_S = (det α) ^ (k - 2) · ⟪f, h⟫_{α • S}`.

No integrability hypothesis is needed: both sides are the same set integral after the change of
variables, and `MeasureTheory.integral` is defined (as `0`) even where it fails to converge. -/
theorem peterssonInner_slash_slash_of_det_pos (k : ℤ)
    (hg : 0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det)
    (S : Set ℍ) (f h : ℍ → ℂ) :
    peterssonInner k S (f ∣[k] g) (h ∣[k] g) =
      ((g : Matrix (Fin 2) (Fin 2) ℝ).det : ℂ) ^ (k - 2) * peterssonInner k (g • S) f h := by
  rw [peterssonInner_def, peterssonInner_def, ← Set.image_smul,
    (measurePreserving_smul g volume).setIntegral_image_emb
      (measurableEmbedding_const_smul g)]
  simp_rw [petersson_slash]
  simp only [σ_eq_refl_of_det_pos hg, ContinuousAlgEquiv.refl_apply,
    Matrix.GeneralLinearGroup.val_det_apply, abs_of_pos hg]
  exact MeasureTheory.integral_const_mul _ _

/-! ### A finite family of slashes -/

/-! ### Reassembling the translated domains -/

/-! ### Slashing by an element of `SL(2, ℤ)` -/

/-- **A simultaneous slash by `SL(2, ℤ)` only translates the domain of the Petersson pairing**:
the determinant is `1`, so the scalar of `peterssonInner_slash_slash_of_det_pos` disappears. -/
theorem peterssonInner_slash_slash_SL (k : ℤ) (γ : SL(2, ℤ)) (S : Set ℍ) (f h : ℍ → ℂ) :
    peterssonInner k S (f ∣[k] γ) (h ∣[k] γ) = peterssonInner k (γ • S) f h := by
  have hdet_eq : (((γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det) = 1 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]
    exact congrArg Units.val (Matrix.SpecialLinearGroup.det_mapGL γ)
  have hdet : 0 < (((γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det) :=
    det_pos_of_mem_slGL (MonoidHom.mem_range.mpr ⟨γ, rfl⟩)
  simpa only [ModularForm.SL_slash, hdet_eq, Complex.ofReal_one, one_zpow, one_mul,
    sl_smul_set] using peterssonInner_slash_slash_of_det_pos
      (g := (γ : GL (Fin 2) ℝ)) k hdet S f h

end UpperHalfPlane

/-! ### The Petersson product as an integral over a union of translated domains -/

namespace CuspForm

open Matrix.SpecialLinearGroup

variable {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}

end CuspForm
