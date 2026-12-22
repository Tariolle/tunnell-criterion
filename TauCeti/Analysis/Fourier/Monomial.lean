/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Mathlib.Topology.Algebra.Module.Equiv
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Module
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Normed.Group.AddCircle
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus
public import Backport.Patch.Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Backport.Patch.Mathlib.Analysis.Normed.Lp.LpEquiv
public import Backport.Patch.Mathlib.Data.Fin.Tuple.Sort
public import Backport.Patch.Mathlib.FieldTheory.IntermediateField.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.Rank
public import Backport.Patch.Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
Mathlib's lemmas about `fourier n : C(AddCircle T, ℂ)` mostly record its behaviour in the index
`n`. This file records the facts about the dependence on the point that translation-invariant
Fourier arguments use: the monomial turns a sum of points into a product, differentiating it
produces the frequency factor `2πin/T` of norm `2π|n|/T`, and consequently it is Lipschitz in a
real parameter with that constant and agrees with its tangent line to second order. Integrating
by parts over one period moves this frequency factor across a monomial reparametrized by the lift
of a degree-one circle map. Since the monomial has modulus `1`, the geometric kernel
`(1 - c * e_m)⁻¹` for `‖c‖ < 1` expands as a uniformly convergent geometric series, which
integrates term by term against an `L¹` function.

* `TauCeti.norm_fourier_apply`: every Fourier monomial on `AddCircle T` has pointwise modulus `1`.
* `TauCeti.fourier_pow`, `TauCeti.fourier_one_pow`: `fourier k ^ m = fourier (m * k)` and
  `fourier 1 ^ m = fourier m` in `C(AddCircle T, ℂ)`.
* `TauCeti.fourier_add_eq_mul`, `TauCeti.star_fourier`: `fourier (m + n) = fourier m * fourier n`
  and `(fourier n)⋆ = fourier (-n)` in `C(AddCircle T, ℂ)`.
* `TauCeti.fourier_apply_add`, `TauCeti.fourier_apply_sub`: `fourier n` turns sums and differences
  of points into `fourier n x * fourier n y` and `fourier n x * fourier (-n) y`.
* `TauCeti.norm_two_pi_I_mul_intCast_div`: `‖2πin/T‖ = 2π/T |n|` for `T > 0`.
* `TauCeti.norm_fourier_coe_sub_le`: `‖e_n φ - e_n ψ‖ ≤ ‖2πin/T‖ |φ - ψ|` for real `φ, ψ`.
* `TauCeti.norm_fourier_coe_sub_sub_le`: the second-order bound
  `‖e_n φ - e_n ψ - (φ - ψ) (2πin/T) e_n ψ‖ ≤ ‖2πin/T‖² |φ - ψ|²`.
* `TauCeti.norm_fourier_sub_one_le`: `‖e_n h - 1‖ ≤ ‖2πin/T‖ ‖h‖` on the circle, where `‖h‖` is
  the distance from `h` to `0`.
* `TauCeti.one_le_norm_fourier_sub_one`: `1 ≤ ‖e_n x - 1‖` for `T / (6 |n|) ≤ x ≤ T / (3 |n|)`.
* `TauCeti.integral_fourier_mul_deriv_fourier_comp`: for a `C¹` lift `F` with
  `F (x + T) = F x + T`, `∫₀ᵀ e_{-n} (e_m ∘ F)' = (2πin/T) ∫₀ᵀ e_{-n} (e_m ∘ F)`.
* `TauCeti.continuous_inv_one_sub_mul_fourier`,
  `TauCeti.hasSum_integral_inv_one_sub_mul_fourier`: for `‖c‖ < 1` the geometric kernel
  `(1 - c * e_m)⁻¹` is continuous, and integrating an `L¹` function `f` against it gives
  `∑ n, c ^ n * f̂ (-(n * m))`.
* `UnitAddTorus.mFourier_apply_add`, `UnitAddTorus.mFourier_apply_sub`,
  `TauCeti.UnitAddTorus.mFourier_coe_apply` and
  `UnitAddTorus.norm_mFourier_apply`: the same pointwise facts for the multivariate
  monomials `mFourier n` on the torus `UnitAddTorus d`, whose value at the image of `x : d → ℝ`
  is `exp (2πi ∑ i, n i * x i)`.
* `TauCeti.UnitAddTorus.exp_two_pi_I_mul_equivFun_symm_eq_mFourier`: in the coordinates of a real
  basis, the character `exp (2πi f)` of a real linear form `f` with integer values `n` on the basis
  is `mFourier n`.
* `TauCeti.UnitAddTorus.contDiff_mFourier_coe` and
  `TauCeti.UnitAddTorus.norm_iteratedFDeriv_mFourier_coe_le`: this lift of `mFourier n` is smooth,
  and its `k`-th derivative is bounded by `(2π ∑ i, |n i|) ^ k`.
* `Matrix.mFourier_smulVecHom`, `Matrix.mFourier_comp_smulVecHom`: pulling `mFourier n` back
  along the map of tori induced by an integer matrix `A` gives `mFourier (Aᵀ *ᵥ n)`.
-/

public section

open Complex Real
open scoped ContDiff

namespace TauCeti

variable {T : ℝ}

section GeometricKernel

open MeasureTheory AddCircle

variable [Fact (0 < T)]

end GeometricKernel

end TauCeti

namespace UnitAddTorus

variable {d : Type*} [Fintype d]

end UnitAddTorus

namespace TauCeti.UnitAddTorus

open _root_.UnitAddTorus

variable {d : Type*} [Fintype d]

/-- The value of the multivariate Fourier monomial `mFourier n` at the image of `x : d → ℝ` is
`exp (2πi ∑ i, n i * x i)`. -/
theorem mFourier_coe_apply (n : d → ℤ) (x : d → ℝ) :
    mFourier n (fun i ↦ (x i : UnitAddCircle)) = cexp (2 * π * I * ∑ i, (n i : ℂ) * x i) := by
  simp only [mFourier, ContinuousMap.coe_mk, fourier_coe_apply, ← Complex.exp_sum]
  rw [Finset.mul_sum]
  refine congrArg cexp (Finset.sum_congr rfl fun i _ ↦ ?_)
  push_cast
  ring

end TauCeti.UnitAddTorus

namespace Matrix

open UnitAddTorus

variable {d d' : Type*} [Fintype d] [Fintype d']

end Matrix
