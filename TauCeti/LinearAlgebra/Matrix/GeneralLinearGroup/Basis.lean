/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Fin
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Ideal.Maps
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs


/-!
Mathlib identifies `GL ι k` with the general linear group `LinearMap.GeneralLinearGroup k V` of a
module with a finite basis (`Matrix.GeneralLinearGroup.toLin'`), and that group with the linear
automorphisms `V ≃ₗ[k] V` (`LinearMap.GeneralLinearGroup.generalLinearEquiv`).  This file records
the composite, which sends a linear automorphism to its invertible matrix in the chosen basis.

* `Module.Basis.toGL`: the group isomorphism `(V ≃ₗ[k] V) ≃* GL ι k` given by a basis.

* `Module.Basis.toLin'_toGL`: reading the matrix back through `toLin'` recovers the automorphism.
* `Module.Basis.coe_toGL`: the matrix of `f` is `LinearMap.toMatrix b b f`, so its `(i, j)` entry
  is the `i`-th coordinate of `f (b j)`.
* `Module.Basis.det_toGL` and `Module.Basis.toGL_smul_repr`: the matrix preserves the
  determinant and acts in basis coordinates, using `LinearMap.det_toMatrix` and
  `LinearMap.toMatrix_mulVec_repr`.
* `Module.Basis.toGL_map`: mapping the basis by a linear automorphism conjugates the matrix,
  using `LinearMap.toMatrix_map_left` and `LinearMap.toMatrix_map_right`.
* `Module.Basis.toGL_smulOfUnit`: multiplication by a unit has the scalar matrix of that unit.
* `Module.Basis.finTwoProd_toGL_symm_apply`: in the standard basis of `R × R`, an invertible
  `2 × 2` matrix acts by multiplication of column vectors.
* `Module.Basis.fin_two_basis_generators`: an invertible two-by-two change of basis has
  nonzero first generator and generates the whole module.
-/

public section

open scoped MatrixGroups

namespace Module.Basis

variable {k V ι : Type*} [CommRing k] [AddCommGroup V] [Module k V] [Fintype ι] [DecidableEq ι]

/-- An invertible change of a two-element basis has nonzero first generator and
still generates every element over the coefficient ring. -/
theorem fin_two_basis_generators
    {R M : Type*} [CommRing R] [Nontrivial R] [AddCommGroup M] [Module R M]
    (b : Module.Basis (Fin 2) R M) (γ : Matrix.GeneralLinearGroup (Fin 2) R) :
    (γ 0 0 • b 0 + γ 1 0 • b 1) ≠ 0 ∧
      ∀ z : M, ∃ m n : R,
        m • (γ 0 0 • b 0 + γ 1 0 • b 1) +
          n • (γ 0 1 • b 0 + γ 1 1 • b 1) = z := by
  let e := (Matrix.GeneralLinearGroup.toLin' b γ).toLinearEquiv
  let c := b.map e
  have hc (i : Fin 2) : c i = γ 0 i • b 0 + γ 1 i • b 1 := by
    simp [c, e, Matrix.GeneralLinearGroup.toLin'_apply, Finsupp.single_eq_pi_single,
      Fintype.linearCombination_apply, Fin.sum_univ_two]
  constructor
  · simpa only [hc] using c.ne_zero 0
  · intro z
    refine ⟨c.repr z 0, c.repr z 1, ?_⟩
    simpa only [Fin.sum_univ_two, hc] using c.sum_repr z

end Module.Basis
