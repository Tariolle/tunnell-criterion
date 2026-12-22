/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `GL` and `Matrix.GeneralLinearGroup.det` occur in the statements below.
-- Permutation matrices provide the canonical normalizer action on diagonal matrices.
-- `MulEquiv.piUnits` identifies the units of a product with the product of the units, and is what
-- makes the diagonal embedding a homomorphism.
-- `Subgroup.centralizer` and its maximal-commutative-subgroup API occur below.
-- `Matrix.IsDiag` occurs in the statements below.
-- `Nat.card` occurs in the statement of `TauCeti.natCard_diagonalTorus`.
-- `Nat.card_units`, the number of units of a `GroupWithZero`.

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Algebra.Group.Commute.Units
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Order.Zorn
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.ToLin
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
A family of units indexed by a finite type `ι` is the diagonal of an invertible diagonal matrix,
and this assignment is an injective group homomorphism `TauCeti.diagGL : (ι → kˣ) →* GL ι k`.
Its entries, trace and determinant are recorded here, together with the fact that the diagonal
entries of an invertible diagonal matrix are units.

The image of `diagGL` is the **diagonal torus**

`TauCeti.diagonalTorus k n = (TauCeti.diagGL : (Fin n → kˣ) →* GL (Fin n) k).range`

of `GL n k`, for which three descriptions are given. As the range of an injective homomorphism
it is isomorphic to the coordinatewise units `Fin n → kˣ` (`TauCeti.diagonalTorusEquiv`), whence
its order `(q - 1)ⁿ` over a division semiring with `q` elements
(`TauCeti.natCard_diagonalTorus`). An invertible matrix lies in it exactly when it is diagonal
(`TauCeti.mem_diagonalTorus_iff`). And over a commutative semiring with cancellation by nonzero
elements and at least two units it is its own centralizer (`TauCeti.centralizer_diagonalTorus`),
hence a maximal abelian subgroup of `GL n k`.

The hypothesis that `kˣ` is nontrivial cannot be dropped: over a semiring with a single unit,
such as `𝔽₂`, the torus is trivial (`TauCeti.diagonalTorus_eq_bot`) while its centralizer is the
whole of `GL n k` (`TauCeti.centralizer_diagonalTorus_eq_top`).

A scalar matrix is central in `GL ι k` over any commutative semiring
(`TauCeti.scalar_mem_center`), and `diagGL` sends a constant family to the corresponding scalar
element (`TauCeti.diagGL_const`).

* `TauCeti.diagGL` embeds a family of units as an invertible diagonal matrix.
* `TauCeti.diagonalTorus`: the subgroup of invertible diagonal matrices in `GL n k`.
* `TauCeti.diagonalTorusEquiv`: the identification `(Fin n → kˣ) ≃* diagonalTorus k n`.
* `TauCeti.detOneRescale`: the explicit rescaling of the first column of an invertible matrix
  that makes its determinant one.

* `TauCeti.diagGL_mul_mul_inv_apply`: conjugation by `diagGL t` acts on the `(i, j)` entry by
  `x ↦ tᵢ x tⱼ⁻¹`.
* `TauCeti.isUnit_apply_of_isDiag`: the diagonal entries of an invertible diagonal matrix are
  units.
* `TauCeti.coe_inv_of_coe_eq_diagonal`: over a division ring, the inverse of an invertible
  diagonal matrix is the diagonal matrix of the inverse entries.
* `TauCeti.exists_det_eq_one_mul_map_eq_map_mul_diagGL`: a matrix intertwining another matrix with
  a diagonal matrix can be normalized to have determinant one while preserving the equation.
* `TauCeti.mem_diagonalTorus_iff`: membership in the torus is diagonality of the matrix.
* `TauCeti.mul_diagGL_of_coe_eq_permMatrix`: a permutation matrix moves past a diagonal by
  relabelling its entries.
* `TauCeti.natCard_diagonalTorus`: the torus has `(q - 1)ⁿ` elements over a division semiring
  with `q` elements.
* `TauCeti.neg_one_mem_diagonalTorus` and `TauCeti.map_det_diagonalTorus`: the torus contains `-1`,
  and the determinant maps it onto `kˣ` when `n ≥ 1`.
* `TauCeti.centralizer_diagonalTorus`: the diagonal torus is its own centralizer.
* `TauCeti.mem_centralizer_range_iff_apply_eq_zero_of_coe_eq_diagGL` and
  `TauCeti.mem_centralizer_range_iff_isDiag_of_coe_eq_diagGL`: inside any subgroup, an element
  centralizes a family of diagonal elements exactly when its entries vanish between the
  coordinates the family separates; for a family separating all coordinates, exactly when it is
  diagonal.
* `TauCeti.centralizer_diagonalTorus_eq_top`: over a semiring with a single unit the centralizer
  is instead the whole group.
* `TauCeti.scalar_mem_center` and `TauCeti.centralizer_scalar`: a scalar matrix is central, so its
  centralizer is the whole group.
* `TauCeti.diagGL_const` and `TauCeti.notMem_range_scalar_diagGL`: the diagonal embedding sends a
  constant family to the corresponding scalar element, and it is scalar *only* there.
* `TauCeti.diagGL_const_mul`: scaling all diagonal entries by `a` multiplies by the scalar `a`.

* W. Fulton and J. Harris, *Representation Theory: A First Course* (1991), Lecture 15.
-/

public section

open Matrix

universe u

namespace TauCeti

variable {k : Type u} {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

section Semiring

variable [Semiring k]

/-- Coordinatewise units embed in a general linear group as diagonal matrices. -/
def diagGL : (ι → kˣ) →* GL ι k :=
  (Units.map (Matrix.diagonalRingHom ι k).toMonoidHom).comp
    (MulEquiv.piUnits).symm.toMonoidHom

/-- The matrix underlying `diagGL t` is the diagonal matrix with entries `t i`. -/
@[simp]
theorem diagGL_coe (t : ι → kˣ) :
    (diagGL t : Matrix ι ι k) = Matrix.diagonal fun i => (t i : k) := by
  rfl

section Subsingleton

variable [Subsingleton kˣ]

end Subsingleton

end Semiring

section CommSemiring

variable [CommSemiring k]

section Scalar

end Scalar

section IsLeftCancelMulZero

variable [IsLeftCancelMulZero k] [Nontrivial kˣ]

end IsLeftCancelMulZero

section FamilyCentralizer

variable [IsLeftCancelMulZero k] {X : Type*} {P : Subgroup (GL ι k)} {T : X → P}
  {f : X → ι → kˣ}

end FamilyCentralizer

end CommSemiring

section DivisionRing

variable [DivisionRing k]

end DivisionRing

section Ring

variable [Ring k]

end Ring

variable [CommRing k]

/-- The determinant of a diagonal matrix is the product of its diagonal entries. -/
@[simp]
theorem det_diagGL (t : ι → kˣ) :
    Matrix.GeneralLinearGroup.det (diagGL t) = ∏ i, t i := by
  apply Units.ext
  simp [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_diagonal]

end TauCeti
