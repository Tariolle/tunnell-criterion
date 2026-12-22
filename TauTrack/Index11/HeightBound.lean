
import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.NaiveHeight
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Tactic
import Backport.Patch.Mathlib.Algebra.Order.Group.Cyclic
import Backport.Patch.Mathlib.Analysis.Calculus.ContDiff.RCLike
import Backport.Patch.Mathlib.Analysis.Normed.Field.WithAbs
import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Backport.Patch.Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Backport.Patch.Mathlib.RingTheory.DedekindDomain.Factorization
import Backport.Patch.Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Backport.Patch.Mathlib.RingTheory.Trace.Basic
import Backport.Patch.Mathlib.RingTheory.Valuation.ValuativeRel.Basic
import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
For an integral Weierstrass equation `W` the duplication map on `x`-coordinates is
`x ↦ φ(x) / ψ₂²(x)`, with `φ = x⁴ − b₄x² − 2b₆x − b₈` and `ψ₂² = 4x³ + b₂x² + 2b₄x + b₆`
(Mathlib's `Point.xRep_add_self_of_Y_ne`). Homogenise: `F = dupNum W`, `G = dupDen W`, so that
`x(2P) = F(a, b) / G(a, b)` for `x(P) = a / b`.

* `ptHeight_two_nsmul_some`: `H(2P) · gcd(F(a, b), G(a, b)) = max(|F(a, b)|, |G(a, b)|)` for
  `x(P) = a / b` in lowest terms, where `H` is the multiplicative naive height
  (`naiveHeight_eq_log_ptHeight`: TauCeti's naive height is `log H`). A point of order two is
  included: there `G(a, b) = 0`.
* `DupBounds W ε n K`: the three explicit inputs. `gcd(F(a, b), G(a, b)) ∣ ε` at coprime `(a, b)`,
  `a⁴ + b⁴ ≤ n · max(|F|, |G|)`, and `max(|F|, |G|) ≤ K · max(|a|, |b|)⁴`.
* `DupBounds.four_mul_naiveHeight_le`, `DupBounds.naiveHeight_two_nsmul_le`:
  `4h(P) − log(nε) ≤ h(2P) ≤ 4h(P) + log K` for all `P ∈ E(ℚ)`.
* `naiveHeight_sub_le_canonicalHeight`, `canonicalHeight_le_naiveHeight_add` (any field with
  admissible absolute values): duplication bounds `4h(P) − C₁ ≤ h(2P) ≤ 4h(P) + C₂` give
  `h(P) − C₁/3 ≤ ĥ(P) ≤ h(P) + C₂/3`, by the telescoping series for `ĥ(P) = lim h(2ⁿP)/4ⁿ`.
* `DupBounds.naiveHeight_sub_le_canonicalHeight`, `DupBounds.canonicalHeight_le_naiveHeight_add`:
  hence `h(P) − log(nε)/3 ≤ ĥ(P) ≤ h(P) + log(K)/3` on `E(ℚ)`.
* `DupBounds.pow_le_of_nsmul_eq`: if `n • R = T` with `n ≥ 3`, `R = (X, y)` and `2T = (X₂, Y₂)`
  with `X`, `X₂` integral, then `max(|X|, 1)¹⁰⁸ ≤ max(|X₂|, 1)³ · K · (nε)³⁶`.
* `exists_two_nsmul_some_of_Y_ne`, `xCoord_two_nsmul_some`: the `x`-coordinate of `2P`, over any
  field.
* `false_of_nsmul_eq_of_eq_or`: in a torsion-free group, `n • R = T ≠ 0` with `n ≥ 3` excludes
  `R = ±T` and `2R = ±T`.
* `gcd_dvd_of_identities`: the divisibility `gcd(u, v) ∣ ε` from two Bézout identities
  `A·u + B·v = ε a⁷`, `A′·u + B′·v = ε b⁷` at coprime `(a, b)`.

The canonical height is TauCeti's `Point.canonicalHeight` (the limit of `h(2ⁿP)/4ⁿ` for the naive
height of the `x`-coordinate).
-/

open WeierstrassCurve WeierstrassCurve.Affine Height

namespace TauTrack.Index11

/-! ### The multiplicative height of a rational number -/

/-! ### The duplication forms and the height of `2P` -/

variable (W : WeierstrassCurve ℤ)

/-- The numerator of the duplication map on `x = a / b`, homogenised. -/
def dupNum (a b : ℤ) : ℤ := a ^ 4 - W.b₄ * a ^ 2 * b ^ 2 - 2 * W.b₆ * a * b ^ 3 - W.b₈ * b ^ 4

/-- The denominator of the duplication map on `x = a / b`, homogenised. -/
def dupDen (a b : ℤ) : ℤ := b * (4 * a ^ 3 + W.b₂ * a ^ 2 * b + 2 * W.b₄ * a * b ^ 2 + W.b₆ * b ^ 3)

variable {W}

/-- **Explicit bounds for the duplication forms** `F = dupNum W`, `G = dupDen W` of an integral
Weierstrass equation: the common divisor of `F(a, b)` and `G(a, b)` at coprime `(a, b)` divides
`ε`, and `(a⁴ + b⁴) / n ≤ max(|F|, |G|) ≤ K · max(|a|, |b|)⁴`. -/
structure DupBounds (W : WeierstrassCurve ℤ) (ε n K : ℕ) : Prop where
  ε_pos : 0 < ε
  gcd_dvd : ∀ a b : ℤ, IsCoprime a b → Int.gcd (dupNum W a b) (dupDen W a b) ∣ ε
  le_max : ∀ a b : ℤ, 0 < b → a ^ 4 + b ^ 4 ≤ n * max |dupNum W a b| |dupDen W a b|
  max_le : ∀ a b : ℤ, max |dupNum W a b| |dupDen W a b| ≤ K * max |a| |b| ^ 4

namespace DupBounds

variable {ε n K : ℕ} (hW : DupBounds W ε n K)
include hW

end DupBounds

/-! ### From duplication bounds to the canonical height -/

section Canonical

variable {F : Type*} [Field F] [AdmissibleAbsValues F] [DecidableEq F] {E : Affine F}
  [E.toAffine.IsElliptic]

end Canonical

/-! ### The `x`-coordinate of `2P` -/

section Double

variable {F : Type*} [Field F] [DecidableEq F] {E : Affine F}

end Double

/-! ### A divisibility obstruction in a torsion-free group -/

end TauTrack.Index11
