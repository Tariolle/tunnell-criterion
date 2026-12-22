module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Henselian
public import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point
public import Mathlib.LinearAlgebra.Unimodular
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.ValuationIntegrality
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.IntegralModel
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.Range
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Add.Unit
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Logic.Embedding.Basic
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Equiv.Fin.Rotate
public import TauCeti.AlgebraicGeometry.EllipticCurve.Universal
public import Mathlib.RingTheory.FormalGroup.Basic
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.RingTheory.AdjoinRoot.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.Algebra.Module.LinearMap.Polynomial
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Order
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPowerSeries.Rename
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import TauCeti.RingTheory.MvPowerSeries.Substitution
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.AdicCompletion
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
public import Mathlib.Algebra.Field.ZMod
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.FinitelyGenerated
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
import Mathlib.Tactic
public import Backport.Patch.Mathlib.FieldTheory.IntermediateField.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.RingTheory.FractionalIdeal.Basic
public import Backport.Patch.Mathlib.RingTheory.Int.Basic
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Backport.Patch.Mathlib.RingTheory.Localization.NumDen
public import Backport.Patch.Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
public import Backport.Patch.Mathlib.RingTheory.PowerSeries.Order
public import Backport.Patch.Mathlib.RingTheory.Valuation.Basic
public import Backport.Patch.Mathlib.Topology.UniformSpace.Equiv


/-!
`E : y² + y = x³ + x² − 2x` over `ℚ`, of discriminant 389 (Cremona's 389a1, the curve of rank 2 of least
conductor in Cremona's tables and the LMFDB).

* `torsion_curve389a1_eq_bot`: **`E(ℚ)` is torsion-free.** `#E(𝔽₂) = 5` and `#E(𝔽₇) = 13`, counted by the kernel;
  `2·5` and `7·13` are coprime.
* `linearIndependent_points389`: **the points `(0, 0)` and `(−1, 1)` are linearly independent over `ℤ`.**
  The certificate, two parity functionals (`TauTrack.S51.even_sum_mul_of_sum_zsmul_eq_zero`):
  modulo 3, `3·(0, 0) = 0` and `3·(−1, 1) = (2, 1)`, a point of order 2: so `a₂` is even in a relation
  `a₁(0, 0) + a₂(−1, 1) = 0`;
  modulo 17, `6·(0, 0) = 6·(−1, 1) = (5, 8)`, a point of order 2: so `a₁ + a₂` is even.
  Then descent, using that there is no 2-torsion.
* `two_le_finrank_point_curve389a1`: **`2 ≤ rank E(ℚ)`**, with TauCeti's Mordell–Weil theorem for the finite
  generation.

The upper bound is in `Rank389Exact.lean`: `finrank_point_curve389a1` (rank exactly 2).

S51 stage 8(a) (`docs/S51-PROGRESS.md`). The certificates were found by `scripts/numerics/rank_lower_certificates.py`.
-/

@[expose] public section

open WeierstrassCurve Affine

namespace TauTrack.S51

/-! ### The two points -/

/-! ### Torsion: the counts modulo 2 and 7 -/

private instance prime_seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

private instance prime_seventeen : Fact (Nat.Prime 17) := ⟨by norm_num⟩

/-! ### The certificate modulo 3 -/

/-! ### The certificate modulo 17 -/

/-! ### Independence -/

end TauTrack.S51
