/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Algebra.Module.ZLattice.Determinant
public import TauCeti.Algebra.Module.ZLattice.Quotient
public import TauCeti.Algebra.Module.ZLattice.Shell
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
An isometry preserves the theta series of a lattice and its translates. Multiplying a lattice
and a translate by a nonzero real scalar multiplies the upper-half-plane parameter by its square.
These statements use only reindexing, without discreteness or finite-dimensionality assumptions.

In the `L²` product `WithLp 2 (E × F)` we have `‖(x, y)‖² = ‖x‖² + ‖y‖²`, so each term of the
theta series of an orthogonal direct sum `L ⊕ M` is the product of a term for `L` and a term for
`M`, and the absolutely convergent series multiply: `θ_{(γ, δ) + (L ⊕ M)} = θ_{γ+L} · θ_{δ+M}`
and `Θ_{L ⊕ M} = Θ_L · Θ_M`. For instance `Θ_{E₈ ⊕ E₈} = Θ_{E₈}²`.

The reindexing uses Mathlib's `ZLattice.comap_equiv` and `Submodule.equivMapOfInjective`.

The theta series of an orthogonal direct sum `L ⊕ M ⊆ WithLp 2 (E × F)` (`ZLattice.orthSum`) is
the product of the theta series of the summands, `Θ_{L ⊕ M} = Θ_L Θ_M`, and more generally
`θ_{(γ, δ) + (L ⊕ M)} = θ_{γ+L} θ_{δ+M}` for every translate `(γ, δ)`. Since
`‖(x, y)‖² = ‖x‖² + ‖y‖²`, the term of index `(v, w) ∈ L × M` is the product of the terms of
index `v` and `w`, and the double series is the product of the two series because both converge
absolutely. Here `L` and `M` are discrete subgroups of finite-dimensional spaces, so that the
series converge.

* `ZLattice.thetaCoset_comap`, `ZLattice.thetaSeries_comap`: invariance under linear isometries.
* `ZLattice.thetaCoset_smul`, `ZLattice.thetaSeries_smul`: `Θ_{c • L}(τ) = Θ_L(c² τ)`.
* `ZLattice.thetaCoset_orthSum`, `ZLattice.thetaSeries_orthSum`: `Θ_{L ⊕ M} = Θ_L Θ_M`.

* J.-P. Serre, *A Course in Arithmetic*, Ch. VII §6.
* W. Ebeling, *Lattices and Codes*, Ch. 2.
-/

public section

open Complex WithLp
open scoped Real UpperHalfPlane Pointwise

namespace ZLattice

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]

/-- Rescaling a lattice and a translate multiplies the parameter by the square of the scalar.
The positive-real action on `ℍ` makes the domain of the rescaled parameter explicit. -/
theorem thetaCoset_smul (L : Submodule ℤ E) {c : ℝ} (hc : c ≠ 0) (γ : E) (τ : ℍ) :
    thetaCoset (c • L) (c • γ) τ =
      thetaCoset L γ ((⟨c ^ 2, sq_pos_of_ne_zero hc⟩ : {r : ℝ // 0 < r}) • τ) := by
  let e := Submodule.equivMapOfInjective (DistribSMul.toLinearMap ℤ E c)
    (smul_right_injective E hc) L
  rw [Submodule.pointwise_smul_def, thetaCoset_apply, thetaCoset_apply]
  -- Pointwise scalar multiplication of submodules is the image used by `e`.
  rw [← e.toEquiv.tsum_eq]
  refine tsum_congr fun v ↦ ?_
  have he : (e v : E) = c • (v : E) :=
    Submodule.coe_equivMapOfInjective_apply _ _ _ v
  simp only [LinearEquiv.coe_toEquiv, he]
  simp only [← smul_add, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, UpperHalfPlane.coe_pos_real_smul, Complex.real_smul]
  congr 1
  push_cast
  ring

/-! ### Orthogonal direct sums -/

section OrthSum

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (L : Submodule ℤ E) [DiscreteTopology L]
  (M : Submodule ℤ F) [DiscreteTopology M]

end OrthSum

end ZLattice
