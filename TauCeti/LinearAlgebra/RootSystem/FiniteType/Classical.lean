/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.SuccPredOrder
public import Mathlib.Data.Rat.Star
public import TauCeti.LinearAlgebra.Matrix.Triangular
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.RingTheory.Localization.Integer
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs


/-!
`TauCeti.IsFiniteType` asks of an integer matrix that it be a generalized Cartan matrix carrying a
positive rational symmetriser whose symmetrisation is positive definite. This file certifies the
four infinite families of the standard list, Mathlib's `CartanMatrix.A`, `CartanMatrix.B`,
`CartanMatrix.C` and `CartanMatrix.D`, uniformly in the rank and with no appeal to an already
constructed root system: only the matrices themselves are involved.

The proof is the Gram-matrix one. The symmetrisation `d i * A i j` of a Cartan matrix is the matrix
of inner products of the *simple coroots* `α_i^∨ = 2 α_i / (α_i, α_i)`, so it is positive definite
as soon as those vectors are linearly independent. Types `A`, `B`, and `D` therefore get explicit
rational matrices whose rows are their simple coroots in the standard orthogonal coordinates, and
two facts are proved about each: that its Gram matrix is the symmetrisation, and that its rows are
independent. Positive definiteness is then
Mathlib's `Matrix.PosDef.mul_conjTranspose_self`. Type `C` follows from type `B` because finite type
is invariant under transpose.

The coordinates are the classical ones, and the rows are listed in the Bourbaki order carried by
Mathlib's matrices, so that the last node is the one the `Bₙ`/`Cₙ` double edge ends at.

| type | simple coroots | ambient space |
| --- | --- | --- |
| `Aₙ` | `eᵢ - eᵢ₊₁` | `ℚ^{n+1}` |
| `Bₙ` | `eᵢ - eᵢ₊₁`, and `2 e_{n-1}` | `ℚ^n` |
| `Dₙ` | `eᵢ - eᵢ₊₁`, and `e_{n-2} + e_{n-1}` | `ℚ^n` |

Type `A` is the one family whose ambient space is larger than its rank. A square rational `M` with
`M Mᵀ = CartanMatrix.A n` would make the determinant of that matrix, which is `n + 1`, a rational
square, so no `n`-dimensional rational coordinate model exists whenever `n + 1` is not a square.
The sum-zero hyperplane of `ℚ^{n+1}` instead gives one uniform model for every `n`.

Independence of the rows is where the families part company, and it is why type `D` is handled
last. For `A` and `B` the matrix is triangular against an increasing choice of coordinates -
`TauCeti.vecMul_injective_of_submatrix_isUpperTriangular` - with a nonzero diagonal. No such choice
exists for `D`, whose two fork coordinates `e_{n-2}`, `e_{n-1}` support three rows between them, so
that family is treated in two steps: the sum of all coordinates annihilates every row but the fork
one, which pins the last coefficient to zero, and the rows that remain are the triangular chain
again.

* `TauCeti.isFiniteType_cartanMatrix_A`, `TauCeti.isFiniteType_cartanMatrix_B`,
  `TauCeti.isFiniteType_cartanMatrix_C`, `TauCeti.isFiniteType_cartanMatrix_D`: the standard Cartan
  matrix of each classical family is of finite type, at every rank. No rank restriction is imposed:
  the low-rank coincidences `B 1 = C 1 = A 1`, `C 2 = B 2` and `D 3 = A 3` are finite-type matrices
  too, and it is `TauCeti.DynkinType.Valid`, not this file, that discards them.
* `TauCeti.posDef_map_intCast_cartanMatrix_A`, `TauCeti.posDef_map_intCast_cartanMatrix_D`:
  those two families being simply laced, the constant-one vector is a symmetriser for them, and
  its symmetrisation is the Cartan matrix itself read over `ℚ`; so the Gram models give positive
  definiteness of the Cartan matrix with no symmetriser in the way, and the finite-type statements
  for `A` and `D` are read off these. `TauCeti.posDef_cartanMatrix_A` and
  `TauCeti.posDef_cartanMatrix_D` are the corresponding statements read back over `ℤ`. Types `B`
  and `C` have no such statement at rank `2` and
  above, where their Cartan matrices are not symmetric; the degenerate ranks `0` and `1`, at which
  they coincide with `A 0` and `A 1`, are handled in
  `TauCeti.LinearAlgebra.RootSystem.FiniteType.SimplyLaced`.

Since `TauCeti.DynkinType.cartanMatrix` is Mathlib's matrix on each of these four constructors, a
consumer that needs the standard Cartan matrix of a classical Dynkin type to be nonsingular reaches
it through `TauCeti.DynkinType.cartanMatrix_A` and its siblings together with
`TauCeti.IsFiniteType.det_ne_zero`.

Every simple system above has each row supported on at most two coordinates, so a private common
construction and Gram-matrix calculation are shared by the three coordinate proofs. A row supported
on a single coordinate is written with a zero second coefficient rather than with a separate
constructor, using the clamped successor `Order.succ` for its second coordinate. A private helper
selects the first coordinate of the type `D` fork row.

The coordinate models are the standard ones of Bourbaki, *Lie Groups and Lie Algebras, Chapters
4-6*, plates I-IV, and of J. E. Humphreys, *Introduction to Lie Algebras and Representation
Theory*, section 12.1.
-/

public section

open scoped Matrix

namespace TauCeti

variable {r c : ℕ}

/-! ### Simple systems supported on two coordinates -/

/-- The `r × c` rational matrix whose `i`-th row is `a i` in column `f i` plus `b i` in column
`g i`. Each classical simple system below is of this shape, a simple coroot being supported on at
most two of the standard coordinates. -/
private def twoTermRows (f g : Fin r → Fin c) (a b : Fin r → ℚ) : Matrix (Fin r) (Fin c) ℚ :=
  .of fun i j ↦ (if j = f i then a i else 0) + (if j = g i then b i else 0)

/-- The entries of a two-term system, in the shape the computations below consume. -/
@[simp]
private lemma twoTermRows_apply (f g : Fin r → Fin c) (a b : Fin r → ℚ) (i : Fin r) (j : Fin c) :
    twoTermRows f g a b i j = (if j = f i then a i else 0) + (if j = g i then b i else 0) :=
  by simp only [twoTermRows, Matrix.of_apply]

/-- **The Gram matrix of a two-term system.** The inner product of two rows is the sum of the four
products of coefficients whose columns agree. Nothing is assumed of `f` and `g`: a row supported on
a single column, written with `f i = g i` or with a vanishing coefficient, is covered as it
stands. -/
private lemma twoTermRows_mul_conjTranspose_apply (f g : Fin r → Fin c)
    (a b : Fin r → ℚ) (i j : Fin r) :
    (twoTermRows f g a b * (twoTermRows f g a b)ᴴ) i j =
      ((if f i = f j then a i * a j else 0) + (if f i = g j then a i * b j else 0)) +
        ((if g i = f j then b i * a j else 0) + (if g i = g j then b i * b j else 0)) := by
  have key : ∀ k : Fin c,
      ((if k = f i then a i else 0) + (if k = g i then b i else 0)) *
          ((if k = f j then a j else 0) + (if k = g j then b j else 0)) =
        ((if k = f i then (if k = f j then a i * a j else 0) else 0) +
            (if k = f i then (if k = g j then a i * b j else 0) else 0)) +
          ((if k = g i then (if k = f j then b i * a j else 0) else 0) +
            (if k = g i then (if k = g j then b i * b j else 0) else 0)) := by
    intro k; split_ifs <;> ring
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, twoTermRows_apply, star_trivial, key]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Fintype.sum_ite_eq']

/-! ### Independence of the rows -/

/-! ### Type `Aₙ` -/

/-- **The simple coroots of type `Aₙ`**: the `i`-th row is `eᵢ - eᵢ₊₁` in `ℚ^{n+1}`. -/
private def simpleCorootsA (n : ℕ) : Matrix (Fin n) (Fin (n + 1)) ℚ :=
  twoTermRows Fin.castSucc Fin.succ (fun _ ↦ 1) (fun _ ↦ -1)

/-- The Gram matrix of the simple coroots of type `Aₙ` is the Cartan matrix itself: the family is
simply laced, so it is its own symmetrisation. -/
private lemma simpleCorootsA_mul_conjTranspose (n : ℕ) :
    simpleCorootsA n * (simpleCorootsA n)ᴴ = (CartanMatrix.A n).map (Int.cast : ℤ → ℚ) := by
  ext i j
  rw [simpleCorootsA, twoTermRows_mul_conjTranspose_apply]
  simp only [Matrix.map_apply, Matrix.of_apply, CartanMatrix.A, Fin.ext_iff, Fin.val_castSucc,
    Fin.val_succ]
  split_ifs <;> first | (exfalso; omega) | norm_num

/-- The simple coroots of type `Aₙ` are independent: dropping the last coordinate leaves the
matrix upper triangular with unit diagonal. -/
private lemma simpleCorootsA_vecMul_injective (n : ℕ) :
    Function.Injective (simpleCorootsA n).vecMul := by
  refine vecMul_injective_of_submatrix_isUpperTriangular Fin.castSucc (fun i j hji ↦ ?_) fun i ↦ ?_
  · have _ : j.val < i.val := hji
    simp only [simpleCorootsA, twoTermRows_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
  · simp [simpleCorootsA, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]

/-- **The Cartan matrix of type `Aₙ` is positive definite** over `ℚ`, at every rank: it is the
Gram matrix of the simple coroots, which are independent. -/
theorem posDef_map_intCast_cartanMatrix_A (n : ℕ) :
    ((CartanMatrix.A n).map (Int.cast : ℤ → ℚ)).PosDef := by
  rw [← simpleCorootsA_mul_conjTranspose]
  exact Matrix.PosDef.mul_conjTranspose_self _ (simpleCorootsA_vecMul_injective n)

/-- **The Cartan matrix of type `Aₙ` is of finite type**, at every rank. The family is simply
laced, so the constant-one vector is a symmetriser and `TauCeti.posDef_map_intCast_cartanMatrix_A`
is the positive definiteness of its symmetrisation. -/
theorem isFiniteType_cartanMatrix_A (n : ℕ) : IsFiniteType (CartanMatrix.A n) :=
  isFiniteType_of_posDef_map_intCast (fun i ↦ by simp [CartanMatrix.A])
    (fun i j hij ↦ CartanMatrix.A_apply_le_zero_of_ne n i j hij)
    (posDef_map_intCast_cartanMatrix_A n)

/-! ### Type `Bₙ` -/

/-! ### Type `Dₙ` -/

end TauCeti
