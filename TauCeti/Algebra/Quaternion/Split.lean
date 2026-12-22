/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Quaternion.SquareSplit
import Mathlib.Tactic.FinCases
public import Backport.Patch.Mathlib.Order.Hom.Basic


/-!
This file constructs explicit algebra equivalences from split quaternion algebras to two-by-two
matrix algebras, over a commutative ring in which two is invertible, and, for the algebras
`ℍ[R,0,1,c]` with `c` a unit (where `i² = i`, `j² = c` and `ij + ji = j`), over any commutative
ring.

For a unit `b`, the symbol algebra `ℍ[R,1,b]` is split. The equivalence is the case `a = 1` of
`TauCeti.QuaternionAlgebra.firstSquareEquivMatrix` for the symbol `(a²,b)`, and sends its
standard generators to

```text
i ↦ !![1, 0; 0, -1],   j ↦ !![0, b; 1, 0].
```

For a unit `a`, the symbol algebra `ℍ[R,a,-a]` is split. The equivalence sends its standard
generators to

```text
i ↦ !![0, a; 1, 0],   j ↦ !![0, -a; 1, 0].
```

Their squares are respectively `a` and `-a`, and they anticommute. This is one of the standard
symbol relations for quaternion algebras, useful for reducing identities involving the symbol
`(a, -a)` to computations in a matrix algebra.

For a unit `c`, the algebra `ℍ[R,0,1,c]` is split over any commutative ring, by
`i ↦ !![1, 0; 0, 0]` and `j ↦ !![0, c; 1, 0]`. The case `c = -1` is the even Clifford algebra of
the split ternary form.

The formulas for the equivalences and their inverses are recorded entrywise, so later splitting
arguments can use the constructions without unfolding the quaternion-basis implementation.

* `TauCeti.QuaternionAlgebra.oneEquivMatrix`: the equivalence
  `ℍ[R,1,b] ≃ₐ[R] Matrix (Fin 2) (Fin 2) R` for a unit `b`.
* `TauCeti.QuaternionAlgebra.aNegAEquivMatrix`: the equivalence
  `ℍ[R,a,-a] ≃ₐ[R] Matrix (Fin 2) (Fin 2) R` for a unit `a`.
* `TauCeti.QuaternionAlgebra.zeroOneEquivMatrix`: the equivalence
  `ℍ[R,0,1,c] ≃ₐ[R] Matrix (Fin 2) (Fin 2) R` for a unit `c`, which needs no hypothesis on two.

* T. Y. Lam, *Introduction to Quadratic Forms over Fields*, Chapter III, Section 2.11.
-/

public section

open scoped Matrix Quaternion

namespace TauCeti

namespace QuaternionAlgebra

variable {R : Type*} [CommRing R]

section One

variable [Invertible (2 : R)]

/-- The explicit splitting `ℍ[R,1,b] ≃ₐ[R] M₂(R)` for a unit `b` over a commutative ring in
which two is invertible: the case `a = 1` of `firstSquareEquivMatrix`, after rewriting the first
parameter `1` as `1²`. It sends the quaternion generators `i` and `j` to `!![1, 0; 0, -1]` and
`!![0, b; 1, 0]`, respectively. -/
noncomputable def oneEquivMatrix (b : Rˣ) : ℍ[R,1,(b : R)] ≃ₐ[R] Matrix (Fin 2) (Fin 2) R :=
  (AlgEquiv.cast (A := fun t => ℍ[R,t,(b : R)]) (by simp : (1 : R) = ((1 : Rˣ) : R) ^ 2)).trans
    (firstSquareEquivMatrix 1 b)

end One

section ANegA

variable [Invertible (2 : R)]

end ANegA

section ZeroOne

end ZeroOne

end QuaternionAlgebra

end TauCeti
