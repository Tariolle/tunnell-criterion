/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- The reduced trace `QuaternionAlgebra.reducedTrace` and the reduced trace pairing
-- `QuaternionAlgebra.reducedTraceForm` occur in the statements below.
-- `Mathlib.LinearAlgebra.Trace` is imported publicly for `LinearMap.trace`, which occurs in the
-- statement of `QuaternionAlgebra.trace_mulLeft`.

public import TauCeti.Algebra.Quaternion.NormForm
public import Mathlib.Algebra.QuadraticAlgebra.Discriminant
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Trace
public import Backport.Patch.Mathlib.Algebra.QuadraticAlgebra.Discriminant
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs


/-!
An algebra equivalence between two quaternion algebras is compatible with all of their
quadratic-form structure: it commutes with quaternion conjugation, preserves the reduced trace,
the reduced trace pairing and the reduced norm, maps the pure quaternions onto the pure
quaternions, and therefore restricts to an isometry of pure norm forms. In the classical
presentation `ℍ[R,a,b]`, this turns an isomorphism `ℍ[R,a,b] ≃ₐ[R] ℍ[R,c,d]` into an isometry
of ternary diagonal forms `⟨-a, -b, ab⟩ ≅ ⟨-c, -d, cd⟩`. It is the step that lets an equality of
quaternion algebras up to isomorphism be read back as an isometry of quadratic forms, as in the
classification of forms of dimension three by their determinant and their quaternion algebra.

The one input is intrinsic: the trace of left multiplication by `x` on the free module
`ℍ[R,c₁,c₂,c₃]` is twice the reduced trace `QuaternionAlgebra.reducedTrace`, the scalar
`x + star x = 2 x.re + c₂ x.imI` (`QuaternionAlgebra.trace_mulLeft`). An algebra equivalence
conjugates left multiplication by `x` into left multiplication by its image, so it preserves this
trace; once `2` is cancellable it preserves the reduced trace, and `star x = (x + star x) - x` is
then preserved as well. Everything else follows formally from `QuaternionAlgebra.self_mul_star`.

* `QuaternionAlgebra.trace_mulLeft`: the trace of left multiplication by a quaternion.
* `QuaternionAlgebra.reducedTrace_eq_of_algEquiv`: an algebra equivalence preserves the reduced
  trace, and `QuaternionAlgebra.congr_reducedTraceForm`: it transports the reduced trace pairing.
* `QuaternionAlgebra.map_star_of_algEquiv`: an algebra equivalence of quaternion algebras commutes
  with conjugation, so that `StarAlgEquiv.ofAlgEquiv` makes it a `⋆`-algebra equivalence.
* `QuaternionAlgebra.normForm_eq_of_algEquiv`: it preserves the reduced norm, and
  `QuaternionAlgebra.normFormIsometryEquivOfAlgEquiv` is the resulting isometry of norm forms.
* `QuaternionAlgebra.re_eq_of_algEquiv` and `QuaternionAlgebra.map_ker_reₗ_of_algEquiv`: between
  algebras `ℍ[R,a,b]` it preserves real parts and maps the pure quaternions onto the pure
  quaternions.
* `QuaternionAlgebra.pureNormFormIsometryEquivOfAlgEquiv`: the restricted isometry of pure norm
  forms, and `QuaternionAlgebra.equivalent_weightedSumSquares_of_algEquiv`: isomorphic quaternion
  algebras `ℍ[R,a,b]` and `ℍ[R,c,d]` have isometric forms `⟨-a, -b, ab⟩` and `⟨-c, -d, cd⟩`.

Everything is stated over a commutative ring in which `2` is regular, which is exactly what
the proof consumes; over a field this is the standing hypothesis that `2` is invertible. Some such
hypothesis is needed for the argument: when `2 = 0` and `c₂ = 0` the trace of left multiplication
vanishes identically, so it carries no information about conjugation.

* T. Y. Lam, *Introduction to Quadratic Forms over Fields* (2005), Chapter III, §2.
* P. Gille, T. Szamuely, *Central Simple Algebras and Galois Cohomology* (2006), §1.1.
-/

public section

open QuadraticMap

open scoped Quaternion

namespace QuaternionAlgebra

variable {R : Type*} [CommRing R]

section General

variable {c₁ c₂ c₃ d₁ d₂ d₃ : R}

end General

section Diagonal

variable {a b c d : R}

end Diagonal

end QuaternionAlgebra

end
