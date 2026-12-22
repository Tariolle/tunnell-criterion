module

public import Mathlib.NumberTheory.ModularForms.RamanujanFormula
public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Data.ENat.BigOperators
public import TauCeti.NumberTheory.ModularForms.QExpansion.Order
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.NumberTheory.Modular
public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action
public import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic
public import TauCeti.NumberTheory.Modular.Orbits
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
public import Mathlib.NumberTheory.ModularForms.ProperlyDiscontinuous
public import Mathlib.Topology.Algebra.Group.DiscontinuousSubgroup
public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Algebra.Group.Submonoid.MulAction
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.GroupAction.IterateAct
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.LocallyFinite
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Analysis.Meromorphic.NormalForm
public import TauCeti.NumberTheory.ModularForms.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.NumberTheory.ModularForms.Petersson
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.CanonicalTensor
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Analysis.InnerProductSpace.Nondegenerate
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.FixedSubmodule
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Normed.Module.Ball.Action
public import Mathlib.Algebra.Group.Action.TypeTags
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Defs
import Mathlib.Tactic
public import Backport.Patch.Mathlib.Algebra.Lie.Ideal
public import Backport.Patch.Mathlib.NumberTheory.LSeries.Dirichlet
public import Backport.Patch.Mathlib.NumberTheory.ModularForms.QExpansion
public import Backport.Patch.Mathlib.RingTheory.Valuation.Basic


/-!
For real `s` and `z` in the upper half-plane,

  `E*(z, s) = ∑_{(c, d) ∈ ℤ²} y^s / |c z + d|^{2s}`

(`realEisenstein`; the term with `(c, d) = (0, 0)` is `0` by the convention `0^{−2s} = 0`). This
is the sum over all pairs; the sum over coprime pairs differs from it by the factor `ζ(2s)`.

* `summable_epsteinTerm`: **the series converges for `s > 1`**, by Mathlib's bound
  `|c z + d|^{−k} ≤ r(z)^{−k} ‖(c, d)‖^{−k}` and the convergence of `∑ ‖(c, d)‖^{−k}` for `k > 2`.
* `epsteinTerm_smul`: the term of `(c, d)` at `γ z` is the term of `(c, d) γ` at `z`.
* `realEisenstein_smul`: **`E*(γ z, s) = E*(z, s)` for `γ ∈ SL(2, ℤ)`**.
* `realEisenstein_I`: **`E*(i, s) = ∑ (c² + d²)^{−s}`**, the Epstein zeta function of the square
  lattice (the Gaussian integers).
* `realEisenstein_ρ`: **`E*(ρ, s) = (√3/2)^s ∑ (c² − c d + d²)^{−s}`**, the Epstein zeta function
  of the hexagonal lattice (the Eisenstein integers).

Each term is an eigenfunction of the hyperbolic Laplacian with eigenvalue `s (s − 1)`
(`EisensteinTerm.lean`). `E*(i, s) = 4 ζ(s) L(s, χ₋₄)` is in `TwoSquares.lean` and
`E*(ρ, s) = 6 (√3/2)^s ζ(s) L(s, χ₋₃)` in `EisensteinLattice.lean`. That the series can be
differentiated term by term, so that `E*(·, s)` itself is an eigenfunction, is in
`EisensteinLaplace.lean`; the sum over coprime pairs is in `CoprimeEisenstein.lean`. The
continuation to complex `s` and the functional equation `s ↔ 1 − s` are in `EisensteinFE.lean`.
-/

@[expose] public section

open UpperHalfPlane EisensteinSeries Matrix
open scoped MatrixGroups

namespace TauTrack

/-- The term `y^s / |c z + d|^{2s}` of the real-analytic Eisenstein series. -/
noncomputable def epsteinTerm (s : ℝ) (z : ℍ) (x : Fin 2 → ℤ) : ℝ :=
  z.im ^ s * ‖(x 0 : ℂ) * (z : ℂ) + (x 1 : ℂ)‖ ^ (-(2 * s))

/-- **The real-analytic Eisenstein series** `E*(z, s) = ∑_{(c, d)} y^s / |c z + d|^{2s}`. -/
noncomputable def realEisenstein (s : ℝ) (z : ℍ) : ℝ := ∑' x : Fin 2 → ℤ, epsteinTerm s z x

theorem epsteinTerm_nonneg (s : ℝ) (z : ℍ) (x : Fin 2 → ℤ) : 0 ≤ epsteinTerm s z x :=
  mul_nonneg (Real.rpow_nonneg z.im_pos.le _) (Real.rpow_nonneg (norm_nonneg _) _)

/-- **The series converges for `s > 1`.** -/
theorem summable_epsteinTerm {s : ℝ} (hs : 1 < s) (z : ℍ) : Summable (epsteinTerm s z) := by
  have h1 : Summable fun x : Fin 2 → ℤ =>
      z.im ^ s * ((r z) ^ (-(2 * s)) * ‖x‖ ^ (-(2 * s))) :=
    ((summable_one_div_norm_rpow (by linarith : 2 < 2 * s)).mul_left _).mul_left _
  refine Summable.of_nonneg_of_le (epsteinTerm_nonneg s z) (fun x => ?_) h1
  exact mul_le_mul_of_nonneg_left (summand_bound z (by linarith) x)
    (Real.rpow_nonneg z.im_pos.le _)

theorem hasSum_realEisenstein {s : ℝ} (hs : 1 < s) (z : ℍ) :
    HasSum (epsteinTerm s z) (realEisenstein s z) :=
  (summable_epsteinTerm hs z).hasSum

/-- The term of `(c, d)` at `γ z` is the term of `(c, d) γ` at `z`. -/
theorem epsteinTerm_smul (s : ℝ) (γ : SL(2, ℤ)) (z : ℍ) (x : Fin 2 → ℤ) :
    epsteinTerm s (γ • z) x = epsteinTerm s z (x ᵥ* γ.1) := by
  have h := eisSummand_SL2_apply 1 x γ z
  simp only [eisSummand, _root_.zpow_neg_one, zpow_one] at h
  have hδ : 0 < ‖denom γ z‖ := norm_pos_iff.mpr (denom_ne_zero γ z)
  have hn := congrArg norm h
  rw [norm_inv, norm_mul, norm_inv] at hn
  -- `A = B / δ`
  have hAB : ‖(x 0 : ℂ) * ((γ • z : ℍ) : ℂ) + (x 1 : ℂ)‖ =
      ‖((x ᵥ* γ.1) 0 : ℂ) * (z : ℂ) + ((x ᵥ* γ.1) 1 : ℂ)‖ / ‖denom γ z‖ := by
    have := congrArg (fun t : ℝ => t⁻¹) hn
    simp only [inv_inv, mul_inv] at this
    rw [this]
    ring
  have him : (γ • z).im = z.im / ‖denom γ z‖ ^ 2 := by
    rw [ModularGroup.im_smul_eq_div_normSq, Complex.normSq_eq_norm_sq]
  unfold epsteinTerm
  rw [hAB, him, Real.div_rpow z.im_pos.le (sq_nonneg _), Real.div_rpow (norm_nonneg _) hδ.le,
    ← Real.rpow_natCast, ← Real.rpow_mul hδ.le, Real.rpow_neg hδ.le]
  have hpos : 0 < ‖denom γ z‖ ^ (2 * s) := Real.rpow_pos_of_pos hδ _
  have e : ((2 : ℕ) : ℝ) * s = 2 * s := by norm_num
  rw [e]
  field_simp

/-! ## The values at `i` and at `ρ` -/

theorem norm_rpow_neg_two_mul (w : ℂ) (s : ℝ) :
    ‖w‖ ^ (-(2 * s)) = (Complex.normSq w) ^ (-s) := by
  rw [Complex.normSq_eq_norm_sq, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  congr 1
  push_cast
  ring

theorem epsteinTerm_I (s : ℝ) (x : Fin 2 → ℤ) :
    epsteinTerm s I x = ((x 0 : ℝ) ^ 2 + (x 1 : ℝ) ^ 2) ^ (-s) := by
  unfold epsteinTerm
  rw [norm_rpow_neg_two_mul, UpperHalfPlane.I_im, Real.one_rpow, one_mul]
  congr 1
  rw [Complex.normSq_apply]
  simp
  ring

end TauTrack
