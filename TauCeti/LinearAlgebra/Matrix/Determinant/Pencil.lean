/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Polynomial
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.SetTheory.Cardinal.Defs
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Span.Basic
public import Backport.Patch.Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Backport.Patch.Mathlib.Algebra.Squarefree.Basic
public import Backport.Patch.Mathlib.Data.Sym.Sym2
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Backport.Patch.Mathlib.RingTheory.Ideal.Quotient.Operations
public import Backport.Patch.Mathlib.RingTheory.Localization.FractionRing


/-!
For square matrices `A` and `B` of size `n` over an integral domain, `t ↦ det (A + t • B)` is a
polynomial in `t` of degree at most `n`, with constant coefficient `det A` and `n`-th coefficient
`det B`. When `det A ≠ 0` it therefore vanishes at no more than `n` values of `t`, and at no more
than `n - 1` values when moreover `det B = 0`.

In particular, only finitely many parameters from a subfield make `1 + t • g`
singular. Over a finite product of fields, one can choose a parameter in any infinite
subset of the source field so that all components are invertible simultaneously.

Over a field with more than `n` elements this shows that invertible matrices are spread through
every subspace of matrices containing one: if a subspace `V` contains an invertible `X`, and
every invertible element of `V` is a scalar multiple of `X`, then `V` is the line through `X`.
Projectively, the line through `X` and any other point `Y` of `V` contains at most `n` singular
points, while it has at least `n + 2` points when the field has more than `n` elements, so it
contains an invertible point other than `X`. When the equations defining `V` are reductions of
integral equations modulo a prime, this one-dimensionality is what makes the solution liftable to
a small integral matrix (`TauCeti.LinearAlgebra.Matrix.ReductionKernel`).

* `Matrix.finite_setOf_det_smul_add_eq_zero`: if some member of a pencil `t • A + B` over a
  domain has nonzero determinant, then only finitely many parameters `t` give zero determinant.
* `Polynomial.eval_det_X_add_C`: `det (X • A + B)`, evaluated at `t`, is `det (t • A + B)`.
* `Submodule.eq_span_singleton_of_mem_of_det_ne_zero`: over a field with more than `n` elements,
  a subspace of `n × n` matrices whose invertible elements are the nonzero multiples of one
  invertible matrix is spanned by it.
-/

public section

open Polynomial

namespace Polynomial

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- Evaluating the determinant of the polynomial pencil `X • A + B` at `t` gives
`det (t • A + B)`. -/
theorem eval_det_X_add_C (A B : Matrix n n R) (t : R) :
    (Matrix.det ((X : R[X]) • A.map C + B.map C)).eval t = (t • A + B).det := by
  rw [← coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp [mul_comm (A i j)]

end Polynomial

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [IsDomain R]

end Matrix

namespace Submodule

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]

end Submodule

namespace Matrix

variable {n K L : Type*} [Fintype n] [DecidableEq n] [Field K] [Field L]

end Matrix
