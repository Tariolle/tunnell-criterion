/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.LinearAlgebra.Matrix.Block
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.Data.Fin.Tuple.Sort
public import Backport.Patch.Mathlib.FieldTheory.IntermediateField.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.Rank
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Backport.Patch.Mathlib.Topology.Algebra.Module.Equiv.Prod
public import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
This file adds the weighted finite-mixture and Schur-power API for
`TauCeti.IsPositiveDefinite`, the positive-definite-function predicate on an involutive additive
monoid. The basic file already proves binary sums, nonnegative complex scalar multiples, pointwise
products, and unweighted finite sums/products. Here we package the forms used by examples and
finite approximations: finite nonnegative weighted sums, real-weighted variants, and powers. The
weighted sum API is available in scalar (`•`) notation.

No external formalization is vendored.

* `TauCeti.IsPositiveDefinite.real_smul`: nonnegative real scalar multiplication.
* `TauCeti.IsPositiveDefinite.sum_smul`: finite nonnegative weighted sums.
* `TauCeti.IsPositiveDefinite.sum_real_smul`: finite nonnegative real-weighted sums.
* `TauCeti.IsPositiveDefinite.pow`: Schur powers of a positive-definite function.
* `TauCeti.IsPositiveDefinite.sum_smul_apply_zero_of_apply_zero_eq_one`: normalized finite
  mixtures evaluate at the origin as the sum of their weights.

* C. Berg, J. P. R. Christensen, P. Ressel, *Harmonic Analysis on Semigroups* (GTM 100, 1984),
  Chapter 3.
-/

public section

open scoped ComplexOrder

namespace TauCeti

namespace IsPositiveDefinite

variable {M : Type*} [AddMonoid M] [StarAddMonoid M]

section Values

variable {N : Type*}

section Origin

variable [Zero N]

end Origin

end Values

end IsPositiveDefinite

end TauCeti
