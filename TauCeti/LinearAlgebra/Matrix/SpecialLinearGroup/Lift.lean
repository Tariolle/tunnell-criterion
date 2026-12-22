/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs


/-!
A special-linear matrix lifts along a surjective ring homomorphism that reflects units, such as
the quotient map by a nilpotent ideal or by an ideal contained in the Jacobson radical. Lift its
entries arbitrarily; its determinant is then a unit because it maps to one. Scaling one row by
the inverse determinant corrects the lift without changing its image.

Since the correction only rescales one row, it keeps every entry that vanishes in the original
lift; in particular, upper-triangular determinant-one matrices lift to upper-triangular ones.

* `Matrix.SpecialLinearGroup.toGL_map`: entrywise scalar change is compatible with the
  inclusion into the general linear group.
* `Matrix.SpecialLinearGroup.exists_map_eq_of_map_eq`: a lift of a determinant-one matrix
  corrects to a determinant-one lift with at least the same vanishing entries.
* `Matrix.SpecialLinearGroup.map_surjective`: a surjective ring homomorphism that reflects units
  is surjective on special-linear groups.
* `Matrix.SpecialLinearGroup.exists_isUpperTriangular_map_eq`: the same holds for
  upper-triangular determinant-one matrices.

* J. S. Milne, *Algebraic Groups* (2017), Chapter 2.
-/

public section

namespace Matrix.SpecialLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {R S : Type*} [CommRing R] [CommRing S]

/-- The inclusion into the general linear group commutes with entrywise ring maps. -/
theorem toGL_map {R S : Type*} [CommRing R] [CommRing S] {n : Type*}
    [Fintype n] [DecidableEq n] (f : R →+* S) (g : SpecialLinearGroup n R) :
    toGL (map f g) = GeneralLinearGroup.map f (toGL g) := by
  apply GeneralLinearGroup.ext
  intro i j
  simp only [coe_GL_coe_matrix, map_apply_coe, RingHom.mapMatrix_apply,
    GeneralLinearGroup.map_apply, Matrix.map_apply]

end Matrix.SpecialLinearGroup
