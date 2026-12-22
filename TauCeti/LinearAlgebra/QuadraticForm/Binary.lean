/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import Mathlib.LinearAlgebra.QuadraticForm.Dual
public import TauCeti.LinearAlgebra.QuadraticForm.Representation
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.QuadraticForm.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs


/-!
This file develops two standard families of binary quadratic forms on `Fin 2 → R`: diagonal forms
`⟨a, b⟩` (`QuadraticMap.weightedSumSquares R ![a, b]`) and general binary forms `[a, b]` with a
unit cross term (`TauCeti.binaryQuadraticForm R a b`).

For a diagonal binary form `QuadraticMap.weightedSumSquares R ![a, b]` on `Fin 2 → R`,
classically written `⟨a, b⟩`, this file proves the two normal-form theorems that pin such a form
down.

The first is the **representation normal form**: a unit `c` is represented by `⟨a, b⟩` exactly
when `c` may be taken as the first coefficient, the second being forced to `a * b * c`. Its
content is a single explicit change of variables. If `a x² + b y² = c` with `c` invertible, then
the vector `(x, y)` and its orthogonal companion `(-b y, a x)` form a basis, because the
determinant of the pair is exactly `c`, and reading `⟨a, b⟩` in that basis gives `⟨c, a b c⟩`.
Since `a * b * c` and `a * b * c⁻¹` differ by the square `c²`, the two spellings of the second
coefficient found in the sources present the same form. Only the *represented* value has to be a
unit here, so this half of the theory is developed over a commutative ring.

The second is the **binary equivalence criterion**: two binary forms with unit coefficients are
isometric exactly when they have the same discriminant modulo squares and represent a common
unit. One direction follows from the discriminant change-of-variables formula; the other applies
the representation normal form to both sides and compares the forced second coefficients.

Both statements are about the *unit* value set `QuadraticMap.unitValueSet`. Invertibility of the
represented value carries the whole content of the first theorem: every quadratic form represents
`0` through the zero vector, so a reading at `c = 0` says nothing.

The binary quadratic form `TauCeti.binaryQuadraticForm R a b` given by
`a * x 0 ^ 2 + x 0 * x 1 + b * x 1 ^ 2` on `Fin 2 → R` (Elman--Karpenko--Merkurjev, §7.B)
carries a unimodular polar pairing whenever `2 * a = 0` and `2 * b = 0` (in particular whenever
`a = b = 0`, giving the characteristic-free hyperbolic plane `x 0 * x 1`, or in characteristic
two). Over any commutative ring, `binaryQuadraticForm R a 0` and `binaryQuadraticForm R 0 b` are
explicitly isometric to the hyperbolic plane `binaryQuadraticForm R 0 0` via shear isometries.
Over any commutative semiring, the hyperbolic plane is isometric to Mathlib's
`QuadraticForm.dualProd R R`, and `[a, b]` is isometric to `a • [1, a b]` whenever `a` is a unit.
Over any field `binaryQuadraticForm K 1 c` is anisotropic if and only if the Artin--Schreier
polynomial `t ^ 2 + t + c` has no root in `K`.

The polar form of `[a, b]` has Gram matrix `!![2 * a, 1; 1, 2 * b]` in the standard basis, of
determinant `4 * a * b - 1`, so over an integral domain `[a, b]` is *nonsingular* (its polar form is
nondegenerate) exactly when `1 - 4 * a * b ≠ 0`. Conversely, these forms exhaust the binary forms
with nonzero polar form: a quadratic form on a free module with basis `e₀, e₁` satisfying
`polar Q e₀ e₁ = 1` is `[Q e₀, Q e₁]` in these coordinates, and over a field every quadratic form on
a plane with nonzero polar form is isometric to some `[a, b]`. If the polar form is nondegenerate,
any nonzero vector `v` can be taken as the first basis vector, so `Q` is isometric to `[Q v, b]`
for some `b`; in particular a nonsingular plane representing `a ≠ 0` is isometric to some `[a, b]`.
Applied to an isotropic vector, this shows that a nonsingular plane is isotropic exactly when it is
isometric to the hyperbolic plane `[0, 0]`, in every characteristic.

* `TauCeti.isometryEquivBinaryNormalForm`: the change of variables carrying `⟨c, a b c⟩` to
  `⟨a, b⟩`, built from a solution of `a x² + b y² = c`.
* `TauCeti.binaryQuadraticForm`: the binary quadratic form `a * x 0 ^ 2 + x 0 * x 1 + b * x 1 ^ 2`
  on `Fin 2 → R` (Elman--Karpenko--Merkurjev's `[a, b]`).
* `TauCeti.isometryEquivBinaryQuadraticFormLeft`, `TauCeti.isometryEquivBinaryQuadraticFormRight`:
  explicit shear isometries from `binaryQuadraticForm R a 0` and `binaryQuadraticForm R 0 b` to the
  hyperbolic plane `binaryQuadraticForm R 0 0`.

* `TauCeti.mem_unitValueSet_binary_iff_equivalent`: the representation normal form, Lam I.2.3 (2).
* `TauCeti.equivalent_binaryNormalForm_inv`: the two spellings `a b c` and `a b c⁻¹` of the
  forced second coefficient present the same form.
* `TauCeti.apply_mul_eq_of_equivalent_binary`: a pairing constant on isometric binary forms
  agrees on their discriminants in its first argument.
* `TauCeti.equivalent_binary_iff`: the binary equivalence criterion, Lam I.5.1.
* `TauCeti.represents_binary_one_neg_iff`: coordinate representation criterion for the norm form
  `⟨1, -d⟩`.
* `TauCeti.anisotropic_binary_iff`: `⟨a, b⟩` is anisotropic exactly when `-ab` is not a square;
  `TauCeti.anisotropic_binary_one_neg_iff` is its square-radicand form for `⟨1, -d⟩`.
* `TauCeti.nondegenerate_polarBilin_binaryQuadraticForm_zero`,
  `TauCeti.nondegenerate_polarBilin_binaryQuadraticForm_of_two_mul_eq_zero`,
  `TauCeti.orthogonal_polarBilin_binaryQuadraticForm_span_one_zero_of_two_mul_eq_zero`:
  nondegeneracy of the polar bilinear form of `[a, b]` when `2 * a = 0` and `2 * b = 0`, and polar
  self-orthogonality of the first coordinate axis `R ∙ ![1, 0]` when `2 * a = 0`.
* `TauCeti.isTotallyIsotropic_ker_proj_one_binaryQuadraticForm`,
  `TauCeti.not_anisotropic_binaryQuadraticForm_zero`,
  `TauCeti.not_anisotropic_binaryQuadraticForm_zero_prod`,
  `TauCeti.anisotropic_binaryQuadraticForm_one_iff`: isotropy and Artin--Schreier anisotropy
  criteria for `[a, b]`.
* `TauCeti.toMatrix₂'_polarBilin_binaryQuadraticForm`,
  `TauCeti.det_toMatrix₂'_polarBilin_binaryQuadraticForm`: the Gram matrix `!![2a, 1; 1, 2b]` of
  the polar form of `[a, b]` and its determinant `4ab - 1`.
* `TauCeti.nondegenerate_polarBilin_binaryQuadraticForm_iff`: over an integral domain, `[a, b]` is
  nonsingular if and only if `1 - 4ab ≠ 0`.
* `TauCeti.equivalent_binaryQuadraticForm_zero_dualProd`: the hyperbolic plane `[0, 0]` is
  isometric to `QuadraticForm.dualProd R R` over every commutative semiring.
* `TauCeti.equivalent_binaryQuadraticForm_smul_one`: `[a, b] ≅ a • [1, a b]` for a unit `a`.
* `QuadraticMap.basisRepr_eq_binaryQuadraticForm`,
  `QuadraticMap.equivalent_binaryQuadraticForm_of_linearIndependent`: a basis `e₀, e₁` with
  `polar Q e₀ e₁ = 1` presents `Q` as `[Q e₀, Q e₁]`.
* `QuadraticMap.exists_equivalent_binaryQuadraticForm`: over a field, a quadratic form on a plane
  with nonzero polar form is isometric to some `[a, b]`.
* `QuadraticMap.exists_equivalent_binaryQuadraticForm_of_ne_zero`,
  `QuadraticMap.exists_equivalent_binaryQuadraticForm_of_represents`: on a nonsingular plane, every
  nonzero vector `v` gives `Q ≅ [Q v, b]` for some `b`, so a represented value `a ≠ 0` gives
  `Q ≅ [a, b]` for some `b`.
* `QuadraticMap.equivalent_binaryQuadraticForm_zero_iff_not_anisotropic`: a nonsingular plane is
  isotropic if and only if it is isometric to the hyperbolic plane `[0, 0]`.

* R. Elman, N. Karpenko, and A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic Forms*,
  American Mathematical Society Colloquium Publications 56 (2008), Chapter II, §7.B
  (Notation 7.3, Remark 7.4, Examples 7.5--7.6 and Proposition 7.19).
* T. Y. Lam, *Introduction to Quadratic Forms over Fields*, Graduate Studies in Mathematics 67,
  American Mathematical Society (2005), Chapter I, Proposition 2.3 and Proposition 5.1.
-/

public section

open QuadraticMap

namespace TauCeti

universe u

section CommSemiring

variable {R : Type u} [CommSemiring R]

/-- A binary diagonal form represents its first coefficient. -/
theorem represents_binary_left (a b : R) : Represents (weightedSumSquares R ![a, b]) a :=
  (represents_iff _ _).mpr <| Set.mem_range.mpr
    ⟨![1, 0], by simp [weightedSumSquares_apply, Fin.sum_univ_two]⟩

/-- The first coefficient of a binary diagonal form lies in its unit value set. -/
theorem mem_unitValueSet_binary_left (a : Rˣ) (b : R) :
    a ∈ unitValueSet (weightedSumSquares R ![(a : R), b]) :=
  mem_unitValueSet.mpr (represents_binary_left _ _)

end CommSemiring

section CommRing

variable {R : Type u} [CommRing R]

/-- The **binary representation normal form** as an explicit change of variables: a solution of
`a x² + b y² = c` with `c` invertible carries `⟨c, a * b * c⟩` to `⟨a, b⟩`.

The map sends the first standard basis vector to `(x, y)`, on which `⟨a, b⟩` takes the value `c`,
and the second to the orthogonal companion `(-b y, a x)`, on which `⟨a, b⟩` takes the value
`a * b * c`. Its determinant is `a x² + b y² = c`, which is why the hypothesis asks for a unit. -/
def isometryEquivBinaryNormalForm (a b x y : R) (c : Rˣ) (h : a * x ^ 2 + b * y ^ 2 = c) :
    (weightedSumSquares R ![(c : R), a * b * c]).IsometryEquiv (weightedSumSquares R ![a, b]) where
  toFun v := ![x * v 0 - b * y * v 1, y * v 0 + a * x * v 1]
  invFun v := ![(↑c⁻¹ : R) * (a * x * v 0 + b * y * v 1), (↑c⁻¹ : R) * (x * v 1 - y * v 0)]
  map_add' u v := by
    ext i
    fin_cases i <;> · simp; ring
  map_smul' r v := by
    ext i
    fin_cases i <;> · simp; ring
  left_inv v := by
    have hc : (↑c⁻¹ : R) * (a * x ^ 2 + b * y ^ 2) = 1 := by rw [h]; exact c.inv_mul
    ext i
    fin_cases i <;> simp
    · linear_combination v 0 * hc
    · linear_combination v 1 * hc
  right_inv v := by
    have hc : (↑c⁻¹ : R) * (a * x ^ 2 + b * y ^ 2) = 1 := by rw [h]; exact c.inv_mul
    ext i
    fin_cases i <;> simp
    · linear_combination v 0 * hc
    · linear_combination v 1 * hc
  map_app' v := by
    simp only [weightedSumSquares_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul]
    linear_combination (v 0 * v 0 + a * b * (v 1 * v 1)) * h

/-- **The binary representation normal form**, Lam I.2.3 (2): a unit represented by a binary
diagonal form may be taken as its first coefficient. -/
theorem equivalent_binaryNormalForm_of_mem_unitValueSet {a b : R} {c : Rˣ}
    (h : c ∈ unitValueSet (weightedSumSquares R ![a, b])) :
    (weightedSumSquares R ![a, b]).Equivalent
      (weightedSumSquares R ![(c : R), a * b * c]) := by
  obtain ⟨v, hv⟩ := Set.mem_range.mp
    ((represents_iff _ _).mp (mem_unitValueSet.mp h))
  rw [weightedSumSquares_apply, Fin.sum_univ_two] at hv
  refine ⟨(isometryEquivBinaryNormalForm a b (v 0) (v 1) c ?_).symm⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] at hv
  linear_combination hv

/-- Two binary diagonal forms with unit coefficients that have the same discriminant modulo
squares and represent a common unit are isometric. This is the substantial direction of
Lam I.5.1, and it needs no assumption on the characteristic. -/
theorem equivalent_binary_of_isSquare_of_mem_unitValueSet {a b c d e : Rˣ}
    (hdisc : IsSquare (a * b * (c * d)))
    (hab : e ∈ unitValueSet (weightedSumSquares R ![(a : R), (b : R)]))
    (hcd : e ∈ unitValueSet (weightedSumSquares R ![(c : R), (d : R)])) :
    (weightedSumSquares R ![(a : R), (b : R)]).Equivalent
      (weightedSumSquares R ![(c : R), (d : R)]) := by
  obtain ⟨t, ht⟩ := hdisc
  refine (equivalent_binaryNormalForm_of_mem_unitValueSet hab).trans
    (Equivalent.trans ?_
      (equivalent_binaryNormalForm_of_mem_unitValueSet hcd).symm)
  refine ⟨QuadraticForm.isometryEquivWeightedSumSquaresWeightedSumSquares ![1, t * (c * d)⁻¹] ?_⟩
  intro i
  fin_cases i
  · simp
  · have hu : c * (d * (e * (t * (c * d)⁻¹) ^ 2)) = a * (b * e) := by
      rw [pow_two]
      calc
        c * (d * (e * ((t * (c * d)⁻¹) * (t * (c * d)⁻¹)))) =
            (t * t) * ((c * d)⁻¹ * (c * d)⁻¹ * (c * d)) * e := by ac_rfl
        _ = (a * b * (c * d)) * ((c * d)⁻¹ * (c * d)⁻¹ * (c * d)) * e := by rw [ht]
        _ = a * (b * e) := by simp [mul_assoc]
    simpa [mul_assoc] using congrArg Units.val hu

/-- The binary form `⟨1, -d⟩` represents `a` if and only if `a = x² - d y²` is solvable. -/
theorem represents_binary_one_neg_iff (d a : R) :
    Represents (weightedSumSquares R ![1, -d]) a ↔ ∃ x y : R, a = x ^ 2 - d * y ^ 2 := by
  rw [represents_iff, Set.mem_range]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v 0, v 1, by simp [weightedSumSquares_apply, Fin.sum_univ_two, pow_two]; ring⟩
  · rintro ⟨x, y, rfl⟩
    exact ⟨![x, y], by simp [weightedSumSquares_apply, Fin.sum_univ_two, pow_two]; ring⟩

end CommRing

/-- **Isotropy of a binary diagonal form.** The form `⟨a, b⟩` is anisotropic exactly when `-ab`
is not a square: a zero `(x, y) ≠ 0` of `a x² + b y²` with `y ≠ 0` gives `-ab = (a x / y)²`,
and one with `y = 0` forces `a = 0`. -/
theorem anisotropic_binary_iff {F : Type*} [Field F] (a b : F) :
    (weightedSumSquares F ![a, b]).Anisotropic ↔ ¬IsSquare (-(a * b)) := by
  simp only [QuadraticMap.Anisotropic, weightedSumSquares_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  refine ⟨fun h ⟨r, hr⟩ ↦ ?_, fun h x hx ↦ ?_⟩
  · by_cases ha : a = 0
    · simpa using congrFun (h ![1, 0] (by simp [ha])) 0
    · have := h ![r, a] (by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination -a * hr)
      simpa [ha] using congrFun this 1
  · by_cases h1 : x 1 = 0
    · by_cases ha : a = 0
      · exact absurd ⟨0, by simp [ha]⟩ h
      · have h0 : x 0 = 0 := by simpa [h1, ha] using hx
        funext i
        fin_cases i <;> simp [h0, h1]
    · exact absurd ⟨a * x 0 / x 1, by
        rw [div_mul_div_comm, eq_div_iff (mul_ne_zero h1 h1)]
        linear_combination -a * hx⟩ h

/-- The binary form `⟨1, -d⟩` over a field is anisotropic if and only if `d` is not a square. -/
theorem anisotropic_binary_one_neg_iff {F : Type*} [Field F] (d : F) :
    (weightedSumSquares F ![(1 : F), -d]).Anisotropic ↔ ¬ IsSquare d := by
  simpa using anisotropic_binary_iff (1 : F) (-d)

/-! ### Binary quadratic forms `[a, b]` -/

section BinaryQuadraticForm

section CommSemiring

variable {R : Type u} [CommSemiring R]

end CommSemiring

section CommRing

variable {R : Type u} [CommRing R]

end CommRing

section IsDomain

variable {R : Type u} [CommRing R] [IsDomain R]

end IsDomain

section Field

end Field

end BinaryQuadraticForm

end TauCeti

/-! ### Binary forms `[a, b]` as normal forms -/

namespace QuadraticMap

open Module TauCeti

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

end CommRing

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {Q : QuadraticForm K V}

end Field

end QuadraticMap
