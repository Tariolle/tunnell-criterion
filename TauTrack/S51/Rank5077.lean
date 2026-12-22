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
`E : y² + y = x³ − 7x + 6` over `ℚ`, of discriminant 5077 (Cremona's 5077a1, the curve of rank 3 of least
conductor in Cremona's tables and the LMFDB; the curve of Buhler, Gross and Zagier, Math. Comp. 44 (1985)).

* `torsion_curve5077a1_eq_bot`: **`E(ℚ)` is torsion-free.** `#E(𝔽₂) = 5` and `#E(𝔽₃) = 7`.
* `linearIndependent_points5077`: **the points `(−2, 3)`, `(−1, 3)`, `(0, 2)` are linearly independent over `ℤ`.**
  Three parity functionals (`TauTrack.S51.even_sum_mul_of_sum_zsmul_eq_zero`); in a relation
  `a₁(−2, 3) + a₂(−1, 3) + a₃(0, 2) = 0`:
  modulo 5, with `m = 5` and `T = (0, 2)`: `a₁ + a₃` is even;
  modulo 11, with `m = 9` and `T = (5, 5)`: `a₃` is even;
  modulo 13, with `m = 9` and `T = (4, 6)`: `a₁ + a₂` is even.
* `three_le_finrank_point_curve5077a1`: **`3 ≤ rank E(ℚ)`.**
* `torsion_curve37a1_eq_bot`: the rational torsion of 37a1 is trivial (`#E(𝔽₂) = 5`, `#E(𝔽₃) = 7`); with
  TauCeti's `finrank_point_curve37a1_pos`, `one_le_finrank_point_curve37a1`.

The upper bounds are in `Rank5077Exact.lean` (`finrank_point_curve5077a1`, rank exactly 3) and `Rank37.lean`
(`finrank_point_curve37a1`, rank exactly 1).

S51 stage 8(b) (`docs/S51-PROGRESS.md`). The certificates were found by `scripts/numerics/rank_lower_certificates.py`.
-/

@[expose] public section

open WeierstrassCurve Affine

namespace TauTrack.S51

/-! ### The three points -/

/-! ### Torsion: the counts modulo 2 and 3 -/

private instance prime_five' : Fact (Nat.Prime 5) := ⟨by norm_num⟩

private instance prime_eleven : Fact (Nat.Prime 11) := ⟨by norm_num⟩

private instance prime_thirteen : Fact (Nat.Prime 13) := ⟨by norm_num⟩

/-! ### The certificate modulo 5 -/

/-! ### The certificate modulo 11 -/

/-! ### The certificate modulo 13 -/

/-! ### Independence -/

/-! ### The curve 37a1 -/

end TauTrack.S51
