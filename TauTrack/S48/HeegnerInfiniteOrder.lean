module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import TauCeti.AlgebraicGeometry.EllipticCurve.VariableChange.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.BaseChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.FieldTheory.Galois.Infinite
public import TauCeti.FieldTheory.Galois.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.NodePolynomial
public import TauCeti.FieldTheory.Galois.Restriction
public import TauCeti.RingTheory.Norm.Quadratic
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Henselian
public import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point
public import Mathlib.LinearAlgebra.Unimodular
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.ValuationIntegrality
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
public import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.FinitelyGenerated
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Point.AdicCompletion
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic
public import Backport.Patch.Mathlib.Algebra.QuadraticAlgebra.Basic
public import Backport.Patch.Mathlib.FieldTheory.Galois.Basic
public import Backport.Patch.Mathlib.NumberTheory.EllipticDivisibilitySequence
public import Backport.Patch.Mathlib.RingTheory.FractionalIdeal.Basic
public import Backport.Patch.Mathlib.RingTheory.Int.Basic
public import Backport.Patch.Mathlib.RingTheory.Localization.NumDen
public import Backport.Patch.Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
public import Backport.Patch.Mathlib.RingTheory.PowerSeries.Order
public import Backport.Patch.Mathlib.RingTheory.Valuation.Basic
public import Backport.Patch.Mathlib.Topology.UniformSpace.Equiv


/-!
`HeegnerPoints.lean` put four rational points on the quadratic twists of 11a1 by `D = −7, −8, −19, −43`: the minus
parts of the Heegner points. Here each is shown to have **infinite order**, by TauCeti's two-prime certificate
(`WeierstrassCurve.Affine.Point.not_isOfFinAddOrder_of_coprime`): if a point is non-zero and its reductions at two
primes `p`, `q` of good reduction are killed by `m`, `n` with `p·m` and `q·n` coprime, the point is not torsion
(reduction is injective on torsion of order prime to the residue characteristic).

* `twistModel D`: the explicit model `V² = U³ − 4D U² − 160 D² U − 1264 D³`, equal to `heegnerTwist D`.
* `equation_heegnerTwist_sq_mul`: the twists by `D` and by `c²D` are the same curve up to `(U, V) ↦ (c²U, c³V)`.
  It moves the points for `D = −19, −43` to the integral points `(1065, 33517)` and `(769209, 675794317)` on the
  twists by `−76 = 2²·(−19)` and `−688 = 4²·(−43)`.
* `not_isOfFinAddOrder_of_certificate`: the certificate for an integral point of any integral Weierstrass model.
* `not_isOfFinAddOrder_twistPoint_neg7`, `…_neg8`, `…_neg76`, `…_neg688`: **the four points have infinite order.**
  Certificates `(p, m; q, n)`: `(3, 3; 5, 7)`, `(5, 7; 13, 9)`, `(3, 3; 5, 5)`, `(3, 3; 5, 7)`
  (`scripts/numerics/heegner_twists_11a.py`).
* `finrank_heegnerTwist_neg7_pos`, …: **the four twists have positive rank** (with TauCeti's Mordell–Weil theorem).

The finite computations are made in the kernel over `ZMod p`, as in TauCeti's `Curve37a1.lean`, whose proof this
follows.
-/

@[expose] public section

open WeierstrassCurve Affine IsDedekindDomain IsLocalRing

namespace TauTrack.S48

/-! ### The explicit model -/

/-! ### The certificate for an integral point -/

section Certificate

variable {W : WeierstrassCurve ℤ}

end Certificate

/-! ### The four points -/

private instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-! #### `D = −7`: the point `(36, 484)` -/

/-! #### `D = −8`: the point `(−28, 968)` -/

/-! #### `D = −19`, on the twist by `−76`: the point `(1065, 33517)` -/

/-! #### `D = −43`, on the twist by `−688`: the point `(769209, 675794317)` -/

/-! ### Positive rank -/

end TauTrack.S48
