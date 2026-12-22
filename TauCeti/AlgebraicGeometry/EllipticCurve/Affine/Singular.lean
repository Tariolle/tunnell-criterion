/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Formula.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.VariableChange.Basic
public import Backport.Patch.Mathlib.FieldTheory.IntermediateField.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic


/-!
A Weierstrass model has at most one singular point. This file introduces the predicate for it and
proves that uniqueness, over any reduced commutative ring.

Singularity is taken to be the Jacobian criterion: the equation and both of its formal partial
derivatives vanish. That is what makes sense over an arbitrary commutative ring, and over a field
it is Mathlib's condition, whose `Nonsingular` carries the note that it "is only mathematically
accurate for fields".

Over a general commutative ring uniqueness is not available, but the cube of the difference of the
`x`-coordinates and the fourth power of the difference of the `y`-coordinates vanish, so the two
points differ by a nilpotent in each coordinate; reducedness is exactly what turns that into
equality. Every statement here holds in any characteristic, including two and three.

* `WeierstrassCurve.Affine.IsSingular`: the equation and both formal partials vanish at a point.

* `WeierstrassCurve.Affine.isSingular_iff'` and `WeierstrassCurve.Affine.isSingular_iff`: the
  coefficient-level restatements, the second as the two equalities `Nonsingular` negates.
* `WeierstrassCurve.Affine.isSingular_zero`: singularity at the origin is `a₃ = a₄ = a₆ = 0`.
* `WeierstrassCurve.Affine.equation_iff_of_isSingular`: the equation expanded at a singular point
  `(x₁, y₁)` has no constant or linear terms.
* `WeierstrassCurve.Affine.equation_iff_of_isSingular_zero`: so the equation of a model singular at
  the origin is `y² + a₁ x y = x³ + a₂ x²`.
* `WeierstrassCurve.Affine.equation_iff_mul_eq_cube_of_isSingular` and
  `WeierstrassCurve.Affine.equation_iff_sq_eq_cube_of_isSingular`: factor the equation along the
  tangents at a singular point, with a square when the tangent quadratic has a double root.
* `WeierstrassCurve.Affine.c₄_eq_b₂_sq_of_isSingular_zero`: at such a model, `c₄ = b₂²`.
* `WeierstrassCurve.Affine.c₄_eq_of_isSingular`: at any singular point with tangent slope `α`,
  `c₄ = (2 α + a₁) ^ 4`.
* `WeierstrassCurve.Affine.variableChange_eq_of_isSingular`: the change of variables `⟨1, x, α, y⟩`
  brings the model to `y² + (a₁ + 2 α) x y = x³`.
* `WeierstrassCurve.Affine.isSingular_iff_variableChange`: singularity at a point is singularity at
  the origin of the model translated there.
* `WeierstrassCurve.Affine.isSingular_iff_equation_and_not_nonsingular`: the comparison with
  Mathlib's `Nonsingular`.
* `WeierstrassCurve.Affine.IsSingular.map`, `map_isSingular`, `IsSingular.baseChange` and
  `baseChange_isSingular`: singularity is carried along a coefficient map or a base change, and
  reflected by an injective one.
* `WeierstrassCurve.Affine.IsSingular.evalEval_polynomialX_mem_maximalIdeal` and
  `IsSingular.evalEval_polynomialY_mem_maximalIdeal`: over a local ring, at a solution reducing to
  a singular point both partial values lie in the maximal ideal.
* `WeierstrassCurve.Δ_mem_sq_of_a₆_eq_zero`: if `a₆ = 0` and `a₃`, `a₄` lie in an ideal `I`,
  then `Δ ∈ I²`.
* `WeierstrassCurve.Affine.Δ_mem_sq_of_equation`: at a solution `(x, y)` whose two partial
  values lie in `I`, `Δ ∈ I²`; for `I = 0` this is `IsSingular.Δ_eq_zero`.
* `WeierstrassCurve.Affine.exists_isSingular_of_Δ_eq_zero`: over a perfect field, vanishing of the
  discriminant produces a rational singular point.
* `WeierstrassCurve.Affine.Δ_eq_zero_iff_exists_isSingular`: the resulting characterization of
  singular Weierstrass models over a perfect field.
* `WeierstrassCurve.Affine.exists_isSingular_and_tangent_root_of_Δ_eq_zero`: over an algebraically
  closed field, vanishing of the discriminant produces a singular point together with a root of
  its tangent quadratic.
* `WeierstrassCurve.Affine.pow_sub_eq_zero_of_isSingular_of_isSingular`: two singular points
  satisfy `(x₂ - x₁) ^ 3 = 0` and `(y₂ - y₁) ^ 4 = 0`.
* `WeierstrassCurve.Affine.isNilpotent_sub_of_isSingular_of_isSingular`: so each coordinate
  difference is nilpotent.
* `WeierstrassCurve.Affine.subsingleton_singular`: over a reduced ring they coincide, so a
  Weierstrass model has at most one singular point.
* `WeierstrassCurve.Affine.nonsingular_of_isSingular_zero` and
  `WeierstrassCurve.Affine.ne_zero_of_isSingular_zero`: on a model singular at the origin, the
  solutions with `x ≠ 0` are exactly the nonsingular points.

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.1.
-/

public section

namespace WeierstrassCurve.Affine

open Polynomial

variable {R : Type*} [CommRing R] {W : WeierstrassCurve.Affine R} {x₁ y₁ x₂ y₂ : R}

/-- **A point of a Weierstrass model where the equation and both formal partial derivatives
vanish** — the Jacobian criterion for singularity, which makes sense over any commutative ring.

Over a field this is `W.Equation x y ∧ ¬ W.Nonsingular x y`, recorded as
`isSingular_iff_equation_and_not_nonsingular`. It is stated separately because Mathlib's
`Nonsingular` carries the note that it "is only mathematically accurate for fields", so over a
general ring the three vanishing conditions are what one can actually say. -/
def IsSingular (W : WeierstrassCurve.Affine R) (x y : R) : Prop :=
  W.Equation x y ∧ W.polynomialX.evalEval x y = 0 ∧ W.polynomialY.evalEval x y = 0

/-- **The coefficient-level form of the Jacobian criterion.** -/
theorem isSingular_iff' (W : WeierstrassCurve.Affine R) (x y : R) : W.IsSingular x y ↔
    W.Equation x y ∧ W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) = 0 ∧
      2 * y + W.a₁ * x + W.a₃ = 0 := by
  rw [IsSingular, evalEval_polynomialX, evalEval_polynomialY]

private theorem isSingular_of_twoTorsionPolynomial_eq_zero {F : Type*} [Field F]
    (W : WeierstrassCurve.Affine F) (h2 : (2 : F) ≠ 0) (x : F)
    (hD : 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ = 0)
    (hD' : 12 * x ^ 2 + 2 * W.b₂ * x + 2 * W.b₄ = 0) :
    W.IsSingular x (-(W.a₁ * x + W.a₃) / 2) := by
  rw [isSingular_iff', equation_iff']
  simp only [b₂, b₄, b₆] at hD hD'
  refine ⟨?_, ?_, ?_⟩
  · field_simp [h2]
    linear_combination -hD
  · have h4 : (4 : F) ≠ 0 := by
      have h4' : (4 : F) = 2 * 2 := by norm_num
      rw [h4']
      exact mul_ne_zero h2 h2
    apply (mul_eq_zero.mp ?_).resolve_left h4
    calc
      4 * (W.a₁ * (-(W.a₁ * x + W.a₃) / 2) -
          (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)) =
          -(12 * x ^ 2 + 2 * (W.a₁ ^ 2 + 4 * W.a₂) * x +
            2 * (2 * W.a₄ + W.a₁ * W.a₃)) := by
        field_simp [h2]
        ring
      _ = 0 := by rw [hD']; simp
  · field_simp [h2]
    ring

/-- **A Weierstrass model is singular at the origin exactly when `a₃`, `a₄` and `a₆` vanish**, so
its equation reads `y (y + a₁x) = x² (x + a₂)`. -/
@[simp]
theorem isSingular_zero (W : WeierstrassCurve.Affine R) :
    W.IsSingular 0 0 ↔ W.a₆ = 0 ∧ W.a₄ = 0 ∧ W.a₃ = 0 := by
  rw [IsSingular, equation_zero, evalEval_polynomialX_zero, evalEval_polynomialY_zero, neg_eq_zero]

/-- **The equation expanded at a singular point**: at a singular point `(x₁, y₁)` the constant
and linear terms of the equation vanish, so it reads
`(y - y₁)² + a₁ (x - x₁) (y - y₁) = (x - x₁)³ + (3 x₁ + a₂) (x - x₁)²`. -/
theorem equation_iff_of_isSingular (h : W.IsSingular x₁ y₁) (x y : R) :
    W.Equation x y ↔ (y - y₁) ^ 2 + W.a₁ * (x - x₁) * (y - y₁) =
      (x - x₁) ^ 3 + (3 * x₁ + W.a₂) * (x - x₁) ^ 2 := by
  obtain ⟨hE, hX, hY⟩ := (isSingular_iff' _ _ _).mp h
  rw [equation_iff] at hE ⊢
  constructor <;> intro h'
  · linear_combination h' - hE - (y - y₁) * hY - (x - x₁) * hX
  · linear_combination h' + hE + (y - y₁) * hY + (x - x₁) * hX

/-- At a model singular at the origin the equation reads `y² + a₁ x y = x³ + a₂ x²`. -/
theorem equation_iff_of_isSingular_zero (h : W.IsSingular 0 0) (x y : R) :
    W.Equation x y ↔ y ^ 2 + W.a₁ * x * y = x ^ 3 + W.a₂ * x ^ 2 := by
  simpa using equation_iff_of_isSingular h x y

/-- For a model singular at the origin, `c₄` is the square of `b₂`, the discriminant of the
tangent quadratic `T² + a₁ T - a₂`. -/
theorem c₄_eq_b₂_sq_of_isSingular_zero (h : W.IsSingular 0 0) : W.c₄ = W.b₂ ^ 2 := by
  obtain ⟨-, h₄, h₃⟩ := (isSingular_zero _).1 h
  simp [c₄, b₄, h₄, h₃]

/-- **The Jacobian criterion is Mathlib's singularity condition**, `Nonsingular` being the
conjunction of the equation with the negation of both partials vanishing. -/
theorem isSingular_iff_equation_and_not_nonsingular {W : WeierstrassCurve.Affine R} {x y : R} :
    W.IsSingular x y ↔ W.Equation x y ∧ ¬ W.Nonsingular x y := by
  rw [IsSingular, Nonsingular, not_and_or, not_or, not_ne_iff, not_ne_iff]
  exact and_congr_right fun h ↦ ⟨Or.inr, fun hd ↦ hd.resolve_left (not_not_intro h)⟩

/-- **Singularity at a point is singularity at the origin of the model translated there**,
parallel to `equation_iff_variableChange` and `nonsingular_iff_variableChange`. -/
theorem isSingular_iff_variableChange (W : WeierstrassCurve.Affine R) (x y : R) :
    W.IsSingular x y ↔ (VariableChange.mk 1 x 0 y • W).toAffine.IsSingular 0 0 := by
  rw [isSingular_iff_equation_and_not_nonsingular, isSingular_iff_equation_and_not_nonsingular,
    ← equation_iff_variableChange, ← nonsingular_iff_variableChange]

/-- **Singularity is carried along a coefficient map.** -/
theorem IsSingular.map {S : Type*} [CommRing S] (f : R →+* S) {x y : R} (h : W.IsSingular x y) :
    (W.map f).IsSingular (f x) (f y) := by
  obtain ⟨hE, hX, hY⟩ := h
  refine ⟨hE.map f, ?_, ?_⟩
  · rw [map_polynomialX, map_mapRingHom_evalEval, hX, map_zero]
  · rw [map_polynomialY, map_mapRingHom_evalEval, hY, map_zero]

end WeierstrassCurve.Affine

/-! ### The discriminant at a point of the curve -/

namespace WeierstrassCurve

variable {R : Type*} [CommRing R]

end WeierstrassCurve

namespace WeierstrassCurve.Affine

open Polynomial

variable {R : Type*} [CommRing R] {W : WeierstrassCurve.Affine R} {x₁ y₁ x₂ y₂ : R}

private theorem exists_isSingular_of_Δ_eq_zero_of_two_eq_zero {F : Type*} [Field F]
    [PerfectField F] (W : WeierstrassCurve.Affine F) (h2 : (2 : F) = 0) (hΔ : W.Δ = 0) :
    ∃ x y : F, W.IsSingular x y := by
  classical
  let _ : CharP F 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).2 h2
  by_cases ha₁ : W.a₁ = 0
  · have ha₃pow : W.a₃ ^ 4 = 0 := by
      rw [W.Δ_of_char_two, ha₁] at hΔ
      simpa using hΔ
    have ha₃ : W.a₃ = 0 := (pow_eq_zero_iff (by omega)).mp ha₃pow
    let x : F := (frobeniusEquiv F 2).symm W.a₄
    have hx : x ^ 2 = W.a₄ := frobeniusEquiv_symm_pow_p F 2 W.a₄
    let y : F := (frobeniusEquiv F 2).symm
      (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
    have hy : y ^ 2 = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ :=
      frobeniusEquiv_symm_pow_p F 2
        (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
    refine ⟨x, y, (isSingular_iff' W x y).2 ⟨?_, ?_, ?_⟩⟩
    · rw [equation_iff', ha₁, ha₃, hy]
      ring
    · rw [ha₁, zero_mul, hx]
      linear_combination -(2 * W.a₄ + W.a₂ * x) * h2
    · rw [ha₁, ha₃]
      linear_combination y * h2
  · let x : F := W.a₃ / W.a₁
    let y : F := (x ^ 2 + W.a₄) / W.a₁
    refine ⟨x, y, (isSingular_iff' W x y).2 ⟨?_, ?_, ?_⟩⟩
    · rw [equation_iff']
      apply (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 6 ha₁)
      calc
        W.a₁ ^ 6 * (y ^ 2 + W.a₁ * x * y + W.a₃ * y -
            (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) = W.Δ := by
          dsimp [x, y]
          rw [W.Δ_of_char_two, W.b₈_of_char_two]
          field_simp [ha₁]
          simp only [CharTwo.sub_eq_add]
          linear_combination
            (W.a₃ * W.a₁ ^ 5 * W.a₄ + W.a₃ ^ 2 * W.a₁ ^ 2 * W.a₄ +
              W.a₃ ^ 3 * W.a₁ ^ 3) * h2
        _ = 0 := hΔ
    · dsimp [x, y]
      field_simp [ha₁]
      simp only [CharTwo.ofNat_eq_mod, Nat.reduceMod, CharTwo.sub_eq_add, Nat.cast_zero,
        Nat.cast_one]
      linear_combination (W.a₃ ^ 2 + W.a₁ ^ 2 * W.a₄) * h2
    · dsimp [x, y]
      field_simp [ha₁]
      linear_combination
        (W.a₃ * W.a₁ ^ 3 + W.a₃ ^ 2 + W.a₁ ^ 2 * W.a₄) * h2

private theorem exists_isSingular_of_Δ_eq_zero_of_c₄_eq_zero_of_three_eq_zero
    {F : Type*} [Field F] [PerfectField F] (W : WeierstrassCurve.Affine F)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) = 0) (hc₄ : W.c₄ = 0) (hΔ : W.Δ = 0) :
    ∃ x y : F, W.IsSingular x y := by
  let _ : CharP F 3 := (CharP.charP_iff_prime_eq_zero Nat.prime_three).2 h3
  have h24 : (24 : F) = 0 := by linear_combination (8 : F) * h3
  have hb₂sq : W.b₂ ^ 2 = 0 := by
    rw [c₄] at hc₄
    linear_combination hc₄ + W.b₄ * h24
  have hb₂ : W.b₂ = 0 := (pow_eq_zero_iff two_ne_zero).mp hb₂sq
  have hb₄cube : W.b₄ ^ 3 = 0 := by
    rw [Δ, hb₂] at hΔ
    linear_combination hΔ + (3 * W.b₄ ^ 3 + 9 * W.b₆ ^ 2) * h3
  have hb₄ : W.b₄ = 0 := (pow_eq_zero_iff three_ne_zero).mp hb₄cube
  let x : F := (frobeniusEquiv F 3).symm (-W.b₆)
  have hx : x ^ 3 = -W.b₆ := frobeniusEquiv_symm_pow_p F 3 (-W.b₆)
  have hD : 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ = 0 := by
    rw [hx, hb₂, hb₄]
    linear_combination -W.b₆ * h3
  have hD' : 12 * x ^ 2 + 2 * W.b₂ * x + 2 * W.b₄ = 0 := by
    rw [hb₂, hb₄]
    linear_combination (4 * x ^ 2) * h3
  exact ⟨x, -(W.a₁ * x + W.a₃) / 2,
    isSingular_of_twoTorsionPolynomial_eq_zero W h2 x hD hD'⟩

private theorem exists_isSingular_of_Δ_eq_zero_of_c₄_eq_zero_of_three_ne_zero
    {F : Type*} [Field F] (W : WeierstrassCurve.Affine F) (h2 : (2 : F) ≠ 0)
    (h3 : (3 : F) ≠ 0) (hc₄ : W.c₄ = 0) (hc₆ : W.c₆ = 0) :
    ∃ x y : F, W.IsSingular x y := by
  let x : F := -W.b₂ / 12
  have h12 : (12 : F) ≠ 0 := by
    have h12' : (12 : F) = 2 * 2 * 3 := by norm_num
    rw [h12']
    exact mul_ne_zero (mul_ne_zero h2 h2) h3
  have h216 : (216 : F) ≠ 0 := by
    have h216' : (216 : F) = 2 ^ 3 * 3 ^ 3 := by norm_num
    rw [h216']
    exact mul_ne_zero (pow_ne_zero 3 h2) (pow_ne_zero 3 h3)
  have hD : 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ = 0 := by
    calc
      4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ = -W.c₆ / 216 := by
        dsimp [x]
        simp only [c₆]
        field_simp [h12, h216]
        ring
      _ = 0 := by simp [hc₆]
  have hD' : 12 * x ^ 2 + 2 * W.b₂ * x + 2 * W.b₄ = 0 := by
    calc
      12 * x ^ 2 + 2 * W.b₂ * x + 2 * W.b₄ = -W.c₄ / 12 := by
        dsimp [x]
        simp only [c₄]
        field_simp [h12]
        ring
      _ = 0 := by simp [hc₄]
  exact ⟨x, -(W.a₁ * x + W.a₃) / 2,
    isSingular_of_twoTorsionPolynomial_eq_zero W h2 x hD hD'⟩

private theorem exists_isSingular_of_Δ_eq_zero_of_c₄_ne_zero {F : Type*} [Field F]
    (W : WeierstrassCurve.Affine F) (h2 : (2 : F) ≠ 0)
    (hdisc : W.twoTorsionPolynomial.discr = 0) (hc₄ : W.c₄ ≠ 0) :
    ∃ x y : F, W.IsSingular x y := by
  let n : F := 18 * W.b₆ - W.b₂ * W.b₄
  let x : F := n / W.c₄
  have h4 : (4 : F) ≠ 0 := by
    have h4' : (4 : F) = 2 * 2 := by norm_num
    rw [h4']
    exact mul_ne_zero h2 h2
  have hD : 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ = 0 := by
    have hmul : W.c₄ ^ 3 *
        (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) = 0 := by
      calc
        W.c₄ ^ 3 * (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) =
            -((12 * n + W.b₂ * W.c₄) / 4) * W.twoTorsionPolynomial.discr := by
          dsimp [x, n]
          field_simp [h4, hc₄]
          simp only [c₄, twoTorsionPolynomial, Cubic.discr]
          ring
        _ = 0 := by rw [hdisc, mul_zero]
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 3 hc₄)
  have hD' : 12 * x ^ 2 + 2 * W.b₂ * x + 2 * W.b₄ = 0 := by
    have hmul : W.c₄ ^ 2 * (12 * x ^ 2 + 2 * W.b₂ * x + 2 * W.b₄) = 0 := by
      calc
        W.c₄ ^ 2 * (12 * x ^ 2 + 2 * W.b₂ * x + 2 * W.b₄) =
            -9 * W.twoTorsionPolynomial.discr := by
          dsimp [x, n]
          field_simp [hc₄]
          simp only [c₄, twoTorsionPolynomial, Cubic.discr]
          ring
        _ = 0 := by rw [hdisc, mul_zero]
    exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hc₄)
  exact ⟨x, -(W.a₁ * x + W.a₃) / 2,
    isSingular_of_twoTorsionPolynomial_eq_zero W h2 x hD hD'⟩

/-- **A Weierstrass model of discriminant zero over a perfect field has a rational singular
point.** The perfectness hypothesis is used only for the inseparable residual cases in
characteristics two and three; in particular, the theorem applies to every finite field. -/
theorem exists_isSingular_of_Δ_eq_zero {F : Type*} [Field F] [PerfectField F]
    (W : WeierstrassCurve.Affine F) (hΔ : W.Δ = 0) : ∃ x y : F, W.IsSingular x y := by
  classical
  by_cases h2 : (2 : F) = 0
  · exact exists_isSingular_of_Δ_eq_zero_of_two_eq_zero W h2 hΔ
  · have hdisc : W.twoTorsionPolynomial.discr = 0 := by
      rw [W.twoTorsionPolynomial_discr, hΔ, mul_zero]
    by_cases hc₄ : W.c₄ = 0
    · have hc₆ : W.c₆ = 0 := by
        have h := W.c_relation
        rw [hΔ, hc₄] at h
        apply (pow_eq_zero_iff two_ne_zero).mp
        simpa using (congrArg Neg.neg h).symm
      by_cases h3 : (3 : F) = 0
      · exact exists_isSingular_of_Δ_eq_zero_of_c₄_eq_zero_of_three_eq_zero W h2 h3 hc₄ hΔ
      · exact exists_isSingular_of_Δ_eq_zero_of_c₄_eq_zero_of_three_ne_zero W h2 h3 hc₄ hc₆
    · exact exists_isSingular_of_Δ_eq_zero_of_c₄_ne_zero W h2 hdisc hc₄

end WeierstrassCurve.Affine

end
