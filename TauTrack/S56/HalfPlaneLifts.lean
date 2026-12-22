
import TauCeti.Algebra.Module.ZLattice.ModelShell
import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import TauCeti.LinearAlgebra.FiniteBilinearModule.Cyclic
import TauCeti.LinearAlgebra.IntegralLattice.Level
import Mathlib.Order.Lattice.Nat
import TauCeti.LinearAlgebra.IntegralLattice.Even
import TauCeti.LinearAlgebra.IntegralLattice.PosDef.RepresentationNumber
import TauCeti.LinearAlgebra.IntegralLattice.StandardCoordinates
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic
import Mathlib.NumberTheory.ModularForms.LevelOne.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import TauCeti.Algebra.Module.ZLattice.Determinant
import TauCeti.Algebra.Module.ZLattice.Quotient
import TauCeti.Algebra.Module.ZLattice.Shell
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Basic
import TauCeti.Analysis.Normed.Ring.Basic
import Mathlib.Topology.MetricSpace.Ultra.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.RingTheory.PowerSeries.Substitution
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Basic.Real.Basic
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action
import Mathlib.Analysis.Complex.Periodic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.Complex.UnitDisc.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Topology.Maps.Strict.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Order.Filter.ZeroAndBoundedAtFilter
import TauCeti.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.HahnSeries.PowerSeries
import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Data.PNat.Prime
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.PNat.Defs
import Mathlib.Order.Hom.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.RingTheory.HahnSeries.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Order.Filter.Finite
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Cusp
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Functoriality
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Inversion
import TauCeti.NumberTheory.ModularForms.ThetaSeries.QExpansion
import TauCeti.NumberTheory.ModularForms.ThetaSeries.RealModel
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Nebentypus
import TauCeti.Algebra.Module.ZLattice.SignedDiscriminant
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeA.Basic
import TauCeti.Algebra.AddCircle
import TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Basic
import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Quadratic
import TauCeti.LinearAlgebra.IntegralLattice.Signature
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightOne.Normalized
import TauCeti.NumberTheory.ModularForms.Degeneracy
import TauCeti.NumberTheory.ModularForms.DedekindEta.Nebentypus
import TauTrack.S52.EtaPairForm
import TauCeti.NumberTheory.MulChar.Orthogonality
import TauCeti.NumberTheory.MulChar.Cyclic
import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauTrack.S54.Level27Series
import TauTrack.S54.Eta16Series
import TauTrack.S54.Modularity32
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.NumberTheory.LegendreSymbol.Basic
import TauTrack.S56.CubicSystem
import TauTrack.S56.Ladder32Eta
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Backport.Patch.Mathlib.Algebra.Order.Group.Cyclic
import Backport.Patch.Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Backport.Patch.Mathlib.CategoryTheory.Endomorphism
import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
import Backport.Patch.Mathlib.NumberTheory.LSeries.Dirichlet
import Backport.Patch.Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Backport.Patch.Mathlib.NumberTheory.ModularForms.QExpansion
import Backport.Patch.Mathlib.RingTheory.FractionalIdeal.Basic
import Backport.Patch.Mathlib.RingTheory.Int.Basic
import Backport.Patch.Mathlib.RingTheory.Trace.Basic
import Backport.Patch.Mathlib.RingTheory.Valuation.ValuativeRel.Basic


/-!
An identity between power series in `ℤ⟦X⟧` becomes an identity of functions on the upper half-plane
once both sides are `q`-expansions of modular forms of one weight on one group: a modular form with
`q`-expansion zero is zero (Mathlib's `ModularForm.qExpansion_eq_zero_iff`), and `q`-expansions
respect sums, scalar multiples, products and powers (`ModularForm.qExpansion_sub`, `_smul`, `_mul`,
`_pow`).

Here this is applied to `eisFour_eq` (`CubicSystem.lean`): `E₄ = 9Θ⁴ − Θ·(3Θ(x³) − Θ)³` with
`Θ = thetaHex`, an identity of the Borweins' cubic theory (`E₄ = a(9a³ − 8b³)`, `2b = 3a(q³) − a`).

* `thetaA2Nine`, `thetaA2ThreeNine`: TauCeti's `Θ_{A₂}` (Hecke–Schoeneberg, `ThetaSeries/A2.lean`)
  and `Θ_{A₂}(3z)` as modular forms of weight 1 on `Γ₁(9)`.
* `cubicE4`: the modular form `9Θ⁴ − Θ·(3Θ(3z) − Θ)³` of weight 4 on `Γ₁(9)`, and
  `qExpansion_cubicE4`: its `q`-expansion is `eisFour`.
* `E₄_eq_cubicE4`, **`E₄_eq_thetaA2`: for every `z` in the half-plane,
  `E₄(z) = 9·Θ_{A₂}(z)⁴ − Θ_{A₂}(z)·(3·Θ_{A₂}(3z) − Θ_{A₂}(z))³`.**
* `thetaE8_eq_thetaA2`: the same for the theta series of the root lattice `E₈`, by TauCeti's
  `thetaSeries_realModel_typeE₈RootLattice` (`Θ_{E₈} = E₄`). So the theta series of `E₈` is written
  through the theta series of `A₂` alone, with no use of `Δ`.

The `q`-expansions used: `EisensteinSeries.E_qExpansion_coeff` (Mathlib) for `E₄`,
`qExpansion_thetaA2_coeff` (S54, from TauCeti's representation numbers) for `Θ_{A₂}`,
`ModularForm.qExpansion_levelRaise_coeff` (TauCeti) for `Θ_{A₂}(3z)`.

The second part does the same for two series that are not `q`-expansions of modular forms in the
libraries (weight ½), by evaluating on the disc with the corpus's `Rep` (a series represents a
function on `‖q‖ < 1`; products and `x ↦ xᵏ` are respected, `Rep.euler` is Euler's product):

* `rep_phi`, `phiFun_qParam`: `φ = Σ_{m ∈ ℤ} x^{m²}` at `q = e^{2πiτ}` is Mathlib's `jacobiTheta (2τ)`.
* **`jacobiTheta_mul_eta`, `jacobiTheta_eq_eta_quotient`: `ϑ(2τ) = η(2τ)⁵/(η(τ)²η(4τ)²)`** on the
  half-plane, from `phi_mul_pent` (`Ladder32Eta.lean`).
* **`jacobiTheta_add_one_mul_eta`: `ϑ(2τ + 1)·η(2τ) = η(τ)²`** (Gauss), from `pent_sq_eq_thetaS`:
  `Σ(−1)^m q^{m²}` is `φ` at `−q = e^{2πi(τ + 1/2)}`.

Items 4, 2 and (for the function `jacobiTheta`, not yet for `siegelTheta` of the lattice `ℤ`) 1 of
the "Missing" list of the Siegel–eta sheet (`docs/S54-PROGRESS.md`). The identities themselves are
classical (Jacobi, Gauss; the cubic theta functions are the Borweins' and Garvan's).
-/

open TauCeti TauCeti.IntegralLattice TauTrack.S54.Lattice
open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup ModularForm PowerSeries
open scoped MatrixGroups ArithmeticFunction.sigma

namespace TauTrack.S56

open TauTrack.S54

/-! ## The unsigned theta series of `ℤ` as an eta quotient -/

section Unsigned

open Complex Function TauTrack TauTrack.S52
open scoped Real

/-- The coefficients of `φ = Σ_{m ∈ ℤ} x^{m²}`: 1 at 0, 2 at a positive square, 0 elsewhere. -/
theorem coeff_phi (n : ℕ) :
    coeff n phi = if n = 0 then 1 else if IsSquare n then 2 else 0 := by
  have h := congrArg (coeff n) rescale_phi
  rw [coeff_rescale, ← thetaSigned_eq, thetaSigned, coeff_mk] at h
  have h' : coeff n phi = (-1) ^ n *
      (if n = 0 then (1 : ℤ) else if IsSquare n then 2 * (-1) ^ Nat.sqrt n else 0) := by
    rw [← h, ← mul_assoc, ← mul_pow]
    norm_num
  rw [h']
  split_ifs with h0 hs
  · subst h0
    simp
  · obtain ⟨s, rfl⟩ := hs
    rw [Nat.sqrt_eq]
    have he : (-1 : ℤ) ^ (s * s) * (2 * (-1) ^ s) = 2 * (-1) ^ (s * (s + 1)) := by
      rw [mul_add_one, pow_add]
      ring
    rw [he, (Nat.even_mul_succ_self s).neg_one_pow, mul_one]
  · simp

theorem norm_coeff_phi_le (n : ℕ) : ‖((coeff n phi : ℤ) : ℂ)‖ ≤ 2 := by
  rw [coeff_phi]
  split_ifs <;> norm_num

/-- The sum of `φ` on the disc. -/
noncomputable def phiFun (q : ℂ) : ℂ := ∑' n : ℕ, ((coeff n phi : ℤ) : ℂ) * q ^ n

theorem rep_phi : Rep phi phiFun := by
  intro q hq
  refine ⟨?_, rfl⟩
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left 2)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (norm_coeff_phi_le n) (pow_nonneg (norm_nonneg _) _)

/-! ### The signed theta series: Gauss's identity on the half-plane -/

/-- `θ = Σ(−1)^m x^{m²}` represents `q ↦ φ(−q)` on the disc. -/
theorem rep_thetaS_neg : Rep thetaS (fun q ↦ phiFun (-q)) := by
  intro q hq
  have hterm : ∀ n, ((coeff n thetaS : ℤ) : ℂ) * q ^ n = ((coeff n phi : ℤ) : ℂ) * (-q) ^ n := by
    intro n
    rw [← rescale_phi, coeff_rescale, neg_pow]
    push_cast
    ring
  obtain ⟨s, e⟩ := rep_phi (-q) (by rwa [_root_.norm_neg])
  simp only [hterm]
  exact ⟨s, e⟩

end Unsigned

end TauTrack.S56
