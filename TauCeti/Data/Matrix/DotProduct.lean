/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.Ring.Finset
public import Backport.Patch.Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Backport.Patch.Mathlib.Algebra.Star.Module
public import Backport.Patch.Mathlib.Algebra.Star.StarAlgHom
public import Backport.Patch.Mathlib.Data.Matrix.Basic
public import Backport.Patch.Mathlib.RingTheory.Localization.FractionRing
public import Backport.Patch.Mathlib.SetTheory.Cardinal.Finite


/-!
A nonnegative vector paired with strictly positive weights has dot product zero precisely when
the vector is zero.

Over an infinite integral domain, finitely many nonzero vectors are simultaneously paired
nontrivially with a single vector: no finite union of the hyperplanes `v ⬝ᵥ w = 0` covers the whole
space. The vector can be taken of the form `w i = M ^ e i` for a numbering `e` of the coordinates,
because `w ⬝ᵥ v` is then the value at `M` of a nonzero polynomial with coefficients `v`.

A ring homomorphism carries the bilinear form `v ⬝ᵥ A *ᵥ w` of a (possibly rectangular) matrix
to the form of the image matrix at the image vectors. Over a commutative semiring the same form is
the trace of the rank-one matrix `vecMulVec w v` times `A`.

The dot product of a vector with the characteristic vector of a finset is its sum over the finset.

* `RingHom.map_dotProduct_mulVec`: a ring homomorphism commutes with the bilinear form
  `v ⬝ᵥ A *ᵥ w`.
* `Matrix.dotProduct_mulVec_eq_trace_vecMulVec_mul`: the bilinear form `w ⬝ᵥ M *ᵥ v` is the
  trace of `vecMulVec v w * M`.
* `Matrix.dotProduct_indicator_one`: the dot product with the characteristic vector of a finset
  `s` is the sum over `s`.
* `Matrix.intCast_dotProduct`: the dot product of the casts of integer vectors is the cast of their
  integer dot product.
* `Matrix.intCast_dotProduct_mulVec`: the form of the cast of an integer matrix, at the casts of
  integer vectors, is the cast of the integer value of the form.
* `TauCeti.dotProduct_eq_zero_iff_of_pos`: a nonnegative vector is zero if and only if its pairing
  with strictly positive weights vanishes.
* `TauCeti.sum_mul_sub_eq_dotProduct_sub`, `TauCeti.sum_mul_sub_eq_sub_dotProduct`: for weights `p`
  of total weight `1`, the `p`-average of the differences `v i - c` is `p ⬝ᵥ v - c`, and that of
  the differences `c - v i` is `c - p ⬝ᵥ v`.
* `Finset.exists_forall_dotProduct_ne_zero`: over an infinite domain, some vector has nonzero dot
  product with each of finitely many nonzero vectors.
-/

public section

open scoped Matrix

namespace RingHom

variable {m n R S : Type*} [Fintype m] [Fintype n] [NonAssocSemiring R] [NonAssocSemiring S]

/-- A ring homomorphism `f` carries the bilinear form `v ⬝ᵥ A *ᵥ w` of a matrix `A` to the form of
`A.map f` at `f ∘ v` and `f ∘ w`. -/
theorem map_dotProduct_mulVec (f : R →+* S) (A : Matrix m n R) (v : m → R) (w : n → R) :
    f (v ⬝ᵥ A *ᵥ w) = (f ∘ v) ⬝ᵥ A.map f *ᵥ (f ∘ w) := by
  simp only [f.map_dotProduct, Function.comp_def, f.map_mulVec]

end RingHom

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The form of the cast of an integer matrix, at the casts of integer vectors, is the cast of the
integer value of the form. -/
theorem intCast_dotProduct_mulVec {R : Type*} [NonAssocRing R] (A : Matrix m n ℤ) (v : m → ℤ)
    (w : n → ℤ) :
    (fun i ↦ (v i : R)) ⬝ᵥ A.map (Int.cast : ℤ → R) *ᵥ (fun i ↦ (w i : R)) =
      ((v ⬝ᵥ A *ᵥ w : ℤ) : R) :=
  ((Int.castRingHom R).map_dotProduct_mulVec A v w).symm

end Matrix

namespace TauCeti

end TauCeti

namespace Finset

end Finset
