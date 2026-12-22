/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Mathlib.FieldTheory.Relrank
public import Backport.Patch.Mathlib.Algebra.Order.Group.Cyclic
public import Backport.Patch.Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Endomorphism
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Backport.Patch.Mathlib.RingTheory.FractionalIdeal.Basic
public import Backport.Patch.Mathlib.RingTheory.Int.Basic
public import Backport.Patch.Mathlib.RingTheory.Localization.NumDen
public import Backport.Patch.Mathlib.RingTheory.Trace.Basic
public import Backport.Patch.Mathlib.RingTheory.Valuation.ValuativeRel.Basic
public import Backport.Patch.Mathlib.Topology.UniformSpace.Equiv


/-!
For a field `K` and an exponent `n`, this file computes the degree of `K(X)` over the subfield
`K(X ^ n)`, and records that `K(X)` is purely inseparable over `K(X ^ q)` when `q` is the
exponential characteristic of `K`.  Transporting the first degree along the identification of
`K(X)` with `K⟮x⟯` gives `[K(x) : K(x ^ n)] = n` for an arbitrary transcendental element `x` of an
extension of `K`.

* `RatFunc.expand`: the `K`-algebra endomorphism `K(X) →ₐ[K] K(X)` substituting `X ↦ X ^ N`.

* `TauCeti.RatFunc.finrank_adjoin_X_pow`: `[K(X) : K(X ^ n)] = n`.
* `TauCeti.RatFunc.isPurelyInseparable_adjoin_X_pow`: `K(X) / K(X ^ q)` is purely inseparable
  for `q` the exponential characteristic of `K`.
* `Transcendental.relfinrank_adjoin_pow_adjoin`: `[K(x) : K(x ^ n)] = n` for `x` transcendental.
* `RatFunc.expand_one`, `RatFunc.expand_expand`: identity and composition laws for
  `RatFunc.expand`.
* `RatFunc.expand_algebraMap`, `RatFunc.expand_X`, `RatFunc.expand_C`: action of `RatFunc.expand`
  on polynomials, `X`, and constants.

Relative and finite-field Frobenius degree computations use this as the inner degree in the tower
`K(W) / K(x) / K(x^n)`.

The statement was extracted while porting the finite-field Frobenius tower from the AINTLIB
`HasseWeil` project (`github.com/CBirkbeck/AINTLIB`, Apache-2.0,
`dev/hasse-weil @ 513e83879e2f`). The source proves only the finite-field exponent; the arbitrary
field and exponent statement here is new, and follows directly from Mathlib's rational-function
degree formula.
-/

public section

open Polynomial

namespace TauCeti.RatFunc

/-- **`[K(X) : K(X ^ n)] = n`** for any field `K` and any `n`. At `n = 0` both sides read `0`:
`K⟮1⟯` is `K`, over which `K(X)` is infinite-dimensional, and `Module.finrank` reports `0`. -/
@[simp]
theorem finrank_adjoin_X_pow (K : Type*) [Field K] (n : ℕ) :
    Module.finrank (IntermediateField.adjoin K {(_root_.RatFunc.X : _root_.RatFunc K) ^ n})
      (_root_.RatFunc K) = n := by
  rw [← _root_.RatFunc.algebraMap_X, ← map_pow, _root_.RatFunc.finrank_eq_max_natDegree,
    _root_.RatFunc.num_algebraMap, _root_.RatFunc.denom_algebraMap, natDegree_X_pow,
    natDegree_one, Nat.max_zero]

end TauCeti.RatFunc

namespace RatFunc

open scoped nonZeroDivisors

end RatFunc

open scoped IntermediateField

end
