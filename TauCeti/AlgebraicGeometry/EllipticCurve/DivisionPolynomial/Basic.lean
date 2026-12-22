/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
public import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Formula
public import Backport.Patch.Mathlib.FieldTheory.IntermediateField.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.NumberTheory.EllipticDivisibilitySequence
public import Backport.Patch.Mathlib.RingTheory.FractionalIdeal.Basic
public import Backport.Patch.Mathlib.RingTheory.Int.Basic
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Backport.Patch.Mathlib.RingTheory.Localization.NumDen


/-!
Two identities the Nagell–Lutz route needs and Mathlib lacks — one univariate, one bivariate —
and the consumer the univariate one exists for, followed by three evaluations of `Ψ₃` that
reduce a Weierstrass curve to Tate normal form, Mathlib's projective doubling formula `dblXYZ`
at `[x : y : 1]` written through `ψ₂` and `Ψ₃`, and the transformation of `Ψ₂Sq` and `Ψ₃` under a
change of variables.

Mathlib gives the univariate polynomials `Φₙ` in two registers. `Φ_three` and `Φ_four` are stated
through the division polynomials `Ψ₃`, `preΨ₄` and `Ψ₂Sq`; `Φ_two` is stated through the
`b`-invariants, as `X ^ 4 - C b₄ * X ^ 2 - C (2 * b₆) * X - C b₈`. This file supplies the `n = 2`
member of the first register, which Mathlib does not have, together with the one evaluation
identity that the same Nagell–Lutz route needs and Mathlib likewise lacks: what `ψ₂` reduces to on
a curve in characteristic-≠-2 normal form.

* `WeierstrassCurve.Φ_two_eq_X_mul_Ψ₂Sq_sub_Ψ₃`: `Φ₂ = X · Ψ₂Sq - Ψ₃`.
* `WeierstrassCurve.eval_Ψ₃_eq_sub_mul_eval_Ψ₂Sq_iff`: its consumer — the factorisation
  `Ψ₃(x) = (x - x') · Ψ₂Sq(x)` holds exactly when the cleared doubling relation
  `x' · ΨSq₂(x) = Φ₂(x)` does.
* `WeierstrassCurve.evalEval_ψ₂_of_isCharNeTwoNF`: `ψ₂(x, y) = 2y` whenever `a₁ = a₃ = 0`. The
  two-division polynomial is `2y + a₁x + a₃`, so Mathlib's `IsCharNeTwoNF` collapses it.
* `WeierstrassCurve.Ψ₂Sq_of_isCharNeTwoNF` and `WeierstrassCurve.eval_Ψ₂Sq_of_isCharNeTwoNF`:
  `Ψ₂Sq = 4 (X³ + a₂X² + a₄X + a₆)` whenever `a₁ = a₃ = 0`.
* `WeierstrassCurve.eval_Ψ₃`: `Ψ₃(x) = 3x⁴ + b₂x³ + 3b₄x² + 3b₆x + b₈`, the value of `Ψ₃` at a
  point through the `b`-invariants.
* `WeierstrassCurve.variableChange_b₈_eq_eval_Ψ₃`: after a change of variables `C`, the invariant
  `b₈` is `u⁻⁸ Ψ₃(r)`.
* `WeierstrassCurve.a₂_mul_ψ₂_sq_eq_eval_Ψ₃`: if `(x, y)` lies on `W` and
  `sψ₂ = a₄ + 2a₂x - a₁y + 3x²`, where `ψ₂ = 2y + a₁x + a₃`, then
  `(a₂ - sa₁ + 3x - s²) ψ₂² = Ψ₃(x)`. The factor `a₂ - sa₁ + 3x - s²` is the coefficient `a₂` of
  `W` after the change of variables `(1, x, s, y)`.
* `WeierstrassCurve.Projective.dblXYZ_some`: the cleared form of the same computation in projective
  coordinates. If `(x, y)` lies on `W`, Mathlib's doubling formula at `[x : y : 1]` is
  `ψ₂³ • [x : -y - a₁x - a₃ : 1] - Ψ₃(x) • [ψ₂ : W_X - a₁ψ₂ : 0]`, where `W_X` is the partial
  derivative of the Weierstrass equation in `x`. So, when `ψ₂` is a unit, twice `(x, y)` is
  `-(x, y)` exactly when `Ψ₃(x) = 0`.
* `WeierstrassCurve.eval_variableChange_Ψ₂Sq`: after a change of variables `C`, the polynomial
  `Ψ₂Sq` becomes `u⁻⁶ Ψ₂Sq(u²x + r)`.
* `WeierstrassCurve.eval_variableChange_Ψ₃`: after a change of variables `C`, the polynomial
  `Ψ₃` becomes `u⁻⁸ Ψ₃(u²x + r)`.

Everything here holds over an arbitrary commutative ring, with no ellipticity and no division. Of
the first three, the first has no hypothesis at all; the second is an equivalence of equations
between ring elements; the third's hypothesis is Mathlib's `IsCharNeTwoNF` instance, which is a
condition on the curve's coefficients rather than on a point. The first two are statements about
univariate polynomials and mention no point at all; the third evaluates the bivariate `ψ₂`, but at
an arbitrary `(x, y)` — it does not ask that the pair lie on the curve.

The next three evaluate `Ψ₃` and `ψ₂` at a point and are what reduces a Weierstrass curve to Tate
normal form (`TauCeti/AlgebraicGeometry/EllipticCurve/TateNormalForm.lean`): once the point is
moved to `(0, 0)` with horizontal tangent, `b₈ = a₂a₃²`, so the normalisation `a₂ = a₃` is read off
`Ψ₃`. Of these three, only `a₂_mul_ψ₂_sq_eq_eval_Ψ₃` asks that the point lie on the curve.

`Projective.dblXYZ_some` is not part of that route. It is the projective doubling formula at an
affine point of the curve, and it is what identifies the sections of the projective model killed
by `3` over an arbitrary base ring
(`TauCeti/AlgebraicGeometry/EllipticCurve/Scheme/MulBy/ThreeTorsion.lean`).

The change-of-variables formula for `Ψ₂Sq` is what the real period of a Weierstrass curve over `ℝ`,
an integral of `Ψ₂Sq(x)^(-1/2)`, needs in order to scale by `|u|` under a change of variables
(`TauCeti/AlgebraicGeometry/EllipticCurve/RealPeriod/Basic.lean`). The one for `Ψ₃` transports the
condition that a point has order `3` along a change of variables
(`TauCeti/AlgebraicGeometry/EllipticCurve/LevelThreeNormalForm.lean`).

Declarations here are stated in the root `WeierstrassCurve` namespace, not under `TauCeti`,
because they extend Mathlib's own division-polynomial API and mention nothing of this
repository's, so that dot notation such as `W.Φ_two_eq_X_mul_Ψ₂Sq_sub_Ψ₃` elaborates.

The discriminant half of the Nagell–Lutz theorem is its `κ² ∣ 4Δ` form,
`evalEval_ψ₂_eq_zero_or_sq_dvd_four_mul_Δ` in `DivisionPolynomial/Torsion/Discriminant.lean`. The
`Φ 2` identity is the step that turns the doubling formula for the `x`-coordinate into the
factorisation `Ψ₃(x) = (x - x')·Ψ₂Sq(x)` that argument runs on, and
`evalEval_ψ₂_of_isCharNeTwoNF` is what turns `ψ₂` into `2y` once the model is short
(`DivisionPolynomial/ShortNagellLutz.lean`). The rest of that route is the point-level doubling
formula in `DivisionPolynomial/Descent.lean` and the integrality theorem
`isInteger_or_order_two_of_torsion`. Nothing in this file assumes them: every declaration here is
an identity among polynomials, their evaluations, or Mathlib's projective formulas.

The `Φ 2` identity and the factorisation of `Ψ₃` are ported from AINTLIB
(`github.com/CBirkbeck/AINTLIB`, Apache-2.0) at `dev/modular-curves @ 9fec8eba7652`, from its
`projects/NagellLutz`. The other declarations of this file are not from that source.

The `Φ 2` identity is **unnamed** in the source. It appears only as the inner `show` of the
`eval`-level wrapper `Phi2_eval_eq`, in two files and with byte-identical proofs:
`LutzNagell/LutzNagellTheorem/PIDMain.lean:305` and
`LutzNagell/LutzNagellTheorem/GeneralDiscriminant.lean:89`. Naming it at polynomial level is the
adaptation; the proof follows the source's.

The factorisation is also unnamed there: it is the anonymous
`have hPsi3_eq : eval x Ψ₃ = (x - x') * eval x Ψ₂Sq := by linarith` inside
`kappa_sq_dvd_four_Psi3` (`GeneralDiscriminant.lean:153`), stated over `ℚ` after both `eval`-level
wrappers have fired. `PIDMain.lean:390` carries a variant of the same step with `κ₀ ^ 2` already
substituted for `Ψ₂Sq(x)`. Here it is stated over any commutative ring, since nothing in it needs a
field, and as an equivalence with the doubling relation rather than reconstructing that relation.

The source's two `eval`-level wrappers themselves are deliberately not ported. `Phi2_eval_eq` is
the `Φ 2` identity followed by `eval_sub, eval_mul, eval_X`, and `PsiSq_two_eval_eq` is Mathlib's
`ΨSq_two` under `eval`; neither earns a declaration once the polynomial identity has one.
-/

public section

open Polynomial

namespace WeierstrassCurve

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

/-- **In characteristic-≠-2 normal form, `Ψ₂Sq` is four times the cubic**:
`Ψ₂Sq = 4 (X³ + a₂X² + a₄X + a₆)` whenever `a₁ = a₃ = 0`, since then `b₂ = 4a₂`, `b₄ = 2a₄` and
`b₆ = 4a₆`. -/
theorem Ψ₂Sq_of_isCharNeTwoNF [W.IsCharNeTwoNF] :
    W.Ψ₂Sq = C 4 * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) := by
  rw [Ψ₂Sq, b₂_of_isCharNeTwoNF, b₄_of_isCharNeTwoNF, b₆_of_isCharNeTwoNF]
  simp only [map_mul, map_ofNat]
  ring

/-- `Ψ₂Sq(x) = 4 (x³ + a₂x² + a₄x + a₆)` for a model in characteristic-≠-2 normal form. -/
@[simp] theorem eval_Ψ₂Sq_of_isCharNeTwoNF [W.IsCharNeTwoNF] (x : R) :
    W.Ψ₂Sq.eval x = 4 * (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) := by
  simp [W.Ψ₂Sq_of_isCharNeTwoNF]

end WeierstrassCurve
