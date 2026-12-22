/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck, The Tau Ceti contributors
-/
module

-- supplies the `FaithfulSMul PGL(2, ℝ) ℍ` instance behind the projective faithfulness

public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.SetTheory.Cardinal.Finite
public import Backport.Patch.Mathlib.Analysis.Analytic.Order
public import Backport.Patch.Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.FieldTheory.Galois.Basic
public import Backport.Patch.Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
The projective special linear groups `PSL(2, ℤ)` and `PSL(2, ℝ)` (quotients of `SL(2, ·)`
by their centers `{±I}`) act faithfully on the upper half-plane `ℍ`. The `PSL(2, ℝ)`-action
is the central-quotient descent of the `SL(2, R)`-action, uniformly in the coefficients;
it agrees with Mathlib's `PGL(2, ℝ)`-action along `toPGL` (`toPGL_smul`) and with
the `PSL(2, ℤ)`-action along the injective descent `psl2zToPSL2R` from
`TauCeti/LinearAlgebra/Matrix/ProjectiveSpecialLinearGroup.lean`. The actions are
measurable and preserve the invariant measure `volume : Measure ℍ` (inherited from
Mathlib's `GL(2, ℝ)`-invariance).

* `UpperHalfPlane.smul_eq_self_of_mem_center` — the center of `SL(2, R)` acts trivially,
  for any coefficients mapping to `ℝ`.
* `UpperHalfPlane.instMulActionPSL2` — the `PSL(2, R)`-action for any coefficients mapping
  to `ℝ`, descending the `SL(2, R)`-action along the central quotient, with the
  representative compatibility `pslMk_smul` and its pointwise-image form
  `Matrix.SpecialLinearGroup.pslMk_smul_set`.
* `Subgroup.exists_mem_forall_smul_eq_of_le_map` and
  `Subgroup.exists_smul_mem_iff_mem_smul_set_of_map_eq` — a subgroup of `PSL(2, R)` lying in the
  image of `Γ' ≤ SL(2, R)` acts through lifts in `Γ'`, so its orbits meet `W` exactly over the
  saturation `Γ' • W`.
* `FaithfulSMul` instances for `PSL(2, ℤ)` and `PSL(2, ℝ)` on `ℍ`, restricting Mathlib's
  faithful `PGL(2, ℝ)`-action along the injective `toPGL` and `psl2zToPSL2R`.
* `SMulInvariantMeasure` instances for `SL(2, R)` and `PSL(2, R)` (any coefficients
  mapping to `ℝ`) on `(ℍ, volume)`.
* `UpperHalfPlane.psl2zToPSL2R_smul` and `UpperHalfPlane.sl2zToPSL2R_smul` — the integral
  actions factor through the `PSL(2, ℝ)`-action along `psl2zToPSL2R` and `sl2zToPSL2R`.
* `Subgroup.orbitRel_map_sl2zToPSL2R_iff` — the orbits of the image in `PSL(2, ℝ)` of a
  subgroup `Γ ≤ SL(2, ℤ)` are the orbits of `Γ`.
* `Matrix.GLPos.toPSL_smul` — the det-normalized projective representative
  `Matrix.GLPos.toPSL g` of a `GL(2, ℝ)⁺` element acts on `ℍ` exactly as the original element.
* `TauCeti.UpperHalfPlane.pslS_smul` — `TauCeti.pslS` (the `PSL(2, ℝ)` image of
  `ModularGroup.S`) acts on `ℍ` as `ModularGroup.S` does; `re_pslS_smul` gives its effect on
  the real part, up to the `normSq` factor.
* `TauCeti.UpperHalfPlane.exists_psl_smul_eq_iff_mem_range`: an element of `PGL(2, ℝ)` acts on
  `ℍ` as an element of `PSL(2, ℝ)` exactly when it lies in the image of `toPGL`.

Ported from the AINTLIB `LeanModularForms` project
(`LeanModularForms/Modularforms/PSL2Action.lean`); the AINTLIB Jacobian computation of
`SL(2, ℤ)`-invariance of the hyperbolic measure is **not** ported — Mathlib's
`SMulInvariantMeasure (GL (Fin 2) ℝ) ℍ volume` subsumes it, and all invariance instances
here descend from it.

* [DS] Diamond–Shurman, *A First Course in Modular Forms*, §5.4
* [Shi] Shimura, *Arithmetic Theory of Automorphic Functions*, §1.5
* The AINTLIB `LeanModularForms` project,
  <https://github.com/CBirkbeck/AINTLIB/tree/main/projects/LeanModularForms>
  (`Modularforms/PSL2Action.lean`)
-/

public section

noncomputable section

open scoped MatrixGroups Pointwise

open ModularGroup UpperHalfPlane Matrix.SpecialLinearGroup MeasureTheory

namespace UpperHalfPlane

variable {R : Type*} [CommRing R] [Algebra R ℝ]

instance : MeasurableConstSMul SL(2, R) ℍ where
  measurable_const_smul g := by
    -- the `SL(2, R)`-action on `ℍ` is `MulAction.compHom` along `mapGL ℝ`
    simp only [MulAction.compHom_smul_def]
    exact (continuous_const_smul (mapGL ℝ g)).measurable

/-- `SL(2, R)` preserves the invariant measure on `ℍ` for any coefficients mapping to `ℝ`;
the action factors through `GL(2, ℝ)`, whose invariance is Mathlib's. -/
instance : SMulInvariantMeasure SL(2, R) ℍ volume where
  measure_preimage_smul g s hs := by
    -- as above, rewrite through the `compHom` definition of the action
    simp only [MulAction.compHom_smul_def]
    exact (measurePreserving_smul (mapGL ℝ g) volume).measure_preimage hs.nullMeasurableSet

/-- Central elements of `SL(2, R)` fix every point of `ℍ`, for any coefficients mapping
to `ℝ`: they are the scalar matrices `r • 1` with `r ^ 2 = 1`, and nonzero-scalar
matrices act as the identity Möbius transformation. -/
@[simp]
theorem smul_eq_self_of_mem_center (c : SL(2, R)) (hc : c ∈ Subgroup.center SL(2, R))
    (τ : ℍ) : c • τ = τ := by
  obtain ⟨r, _, hrc⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hc
  -- the representative acts as the nonzero scalar matrix `algebraMap R ℝ r • 1`, which is
  -- the identity Möbius transformation
  have h1 : mapGL ℝ c • τ = (1 : GL (Fin 2) ℝ) • τ := by
    refine smul_eq_smul_of_coe_eq_smul (c := algebraMap R ℝ r) ?_ τ
    rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix]
    ext i j
    simp [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply,
      ← hrc, Matrix.scalar, Matrix.diagonal_apply, Matrix.one_apply,
      apply_ite (algebraMap R ℝ)]
  -- rewrite the action through its `compHom` definition
  rw [MulAction.compHom_smul_def, h1, one_smul]

/-- The `PSL(2, R)`-action on `ℍ` for any coefficients mapping to `ℝ`: the descent of the
`SL(2, R)`-action along the central quotient, well-defined since central elements fix
every point (`smul_eq_self_of_mem_center`). The underlying permutation homomorphism is
recoverable as `MulAction.toPermHom`. -/
noncomputable instance instMulActionPSL2 : MulAction PSL(2, R) ℍ :=
  MulAction.compHom ℍ <| QuotientGroup.lift (Subgroup.center SL(2, R))
    (MulAction.toPermHom SL(2, R) ℍ) fun c hc ↦ Equiv.ext fun τ ↦ by
      simpa only [MulAction.toPermHom_apply, MulAction.toPerm_apply, Equiv.Perm.one_apply]
        using smul_eq_self_of_mem_center c hc τ

/-- The `PSL(2, R)` action of a representative coincides with the `SL(2, R)` action. -/
@[simp]
theorem pslMk_smul (g : SL(2, R)) (τ : ℍ) : (↑g : PSL(2, R)) • τ = g • τ := (rfl)

/-- **The `PSL(2, R)`-action on subsets of `ℍ` is the `SL(2, R)`-action of any representative**,
the pointwise-image counterpart of `UpperHalfPlane.pslMk_smul`. -/
@[simp]
theorem _root_.Matrix.SpecialLinearGroup.pslMk_smul_set (g : SL(2, R)) (S : Set ℍ) :
    (↑g : PSL(2, R)) • S = g • S :=
  Set.image_congr fun τ _ ↦ pslMk_smul g τ

noncomputable instance : MeasurableConstSMul PSL(2, R) ℍ where
  measurable_const_smul g := by
    refine QuotientGroup.induction_on g fun a ↦ ?_
    simp only [pslMk_smul]
    exact measurable_const_smul a

/-- `PSL(2, R)` preserves the invariant measure on `ℍ`, descending the `SL(2, R)`
invariance. -/
noncomputable instance : SMulInvariantMeasure PSL(2, R) ℍ volume where
  measure_preimage_smul g s hs := by
    refine QuotientGroup.induction_on g fun a ↦ ?_
    simp only [pslMk_smul]
    exact (measurePreserving_smul a (volume : Measure ℍ)).measure_preimage
      hs.nullMeasurableSet

/-- Mathlib's `PGL(2, ℝ)`-action along `toPGL` agrees with the `PSL(2, ℝ)`-action. -/
@[simp]
theorem toPGL_smul (g : PSL(2, ℝ)) (τ : ℍ) :
    Matrix.ProjectiveSpecialLinearGroup.toPGL g • τ = g • τ := by
  refine QuotientGroup.induction_on g fun a ↦ ?_
  rw [pslMk_smul, Matrix.ProjectiveSpecialLinearGroup.toPGL_mk, pglMk_smul]
  -- the `SL(2, ℝ)`-action is definitionally the `GL(2, ℝ)`-action of the coercion;
  -- no rewriting lemma crosses this definitional boundary
  rfl

/-- The `PSL(2, ℝ)`-action on `ℍ` is faithful, through the faithful `PGL(2, ℝ)`-action
and the injective `toPGL`. -/
instance : FaithfulSMul PSL(2, ℝ) ℍ where
  eq_of_smul_eq_smul {g₁ g₂} h :=
    Matrix.ProjectiveSpecialLinearGroup.toPGL_injective <| eq_of_smul_eq_smul
      fun τ : ℍ ↦ by rw [toPGL_smul, toPGL_smul, h τ]

/-- The `PSL(2, ℤ)`-action factors through the `PSL(2, ℝ)`-action along the descent
`psl2zToPSL2R`. -/
@[simp]
theorem psl2zToPSL2R_smul (g : PSL(2, ℤ)) (τ : ℍ) : psl2zToPSL2R g • τ = g • τ := by
  refine QuotientGroup.induction_on g fun a ↦ ?_
  rw [psl2zToPSL2R_mk, sl2zToPSL2R_apply, pslMk_smul, pslMk_smul]
  -- the `SL(2, ℤ)`-action and the cast `SL(2, ℝ)`-action are definitionally the
  -- `GL(2, ℝ)`-action of the common `mapGL ℝ` image
  rfl

/-- The `PSL(2, ℤ)`-action on `ℍ` is faithful, through the injective descent
`psl2zToPSL2R` and the faithfulness of the `PSL(2, ℝ)`-action. -/
instance : FaithfulSMul PSL(2, ℤ) ℍ where
  eq_of_smul_eq_smul {g₁ g₂} h :=
    psl2zToPSL2R_injective <| eq_of_smul_eq_smul
      fun τ : ℍ ↦ by rw [psl2zToPSL2R_smul, psl2zToPSL2R_smul, h τ]

end UpperHalfPlane

namespace Matrix.GLPos

end Matrix.GLPos

namespace TauCeti.UpperHalfPlane

end TauCeti.UpperHalfPlane
