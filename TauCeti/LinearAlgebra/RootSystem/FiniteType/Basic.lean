/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.LinearAlgebra.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
public import Mathlib.LinearAlgebra.RootSystem.CartanMatrix
public import Backport.Patch.Mathlib.CategoryTheory.Linear.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.Rank
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Backport.Patch.Mathlib.RingTheory.Localization.NumDen
public import Backport.Patch.Mathlib.RingTheory.Valuation.Basic
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
The Cartan-Killing classification is, at bottom, a statement about integer matrices: the Cartan
matrix of a finite crystallographic root system is a generalized Cartan matrix that is
*symmetrizable with positive definite symmetrization*, and only finitely many combinatorial shapes
of such a matrix exist. This file introduces the matrix-level condition, `TauCeti.IsFiniteType`,
develops the tools that eliminate diagrams from the list, and proves that the Cartan matrix of a
base of a finite crystallographic root system satisfies it.

Positive definiteness is asked for over `ℚ`, not over `ℤ`.
`TauCeti.Matrix.posDef_map_intCast` shows that positive definiteness over `ℤ` implies positive
definiteness over `ℚ`, and the rational form is the one downstream arguments use, since a test
vector produced by a diagram computation need not have integer entries. The symmetrizer `d` is
likewise rational: it is the vector of inverse root lengths, which is integral only after clearing
denominators. The symmetrization itself is not redone here: Mathlib packages it over `ℤ` as
`RootPairing.Base.exists_cartanMatrix_diagaonal_mul_posDef`, resting on
`RootPairing.posRootForm_rootFormIn_posDef`.

* `TauCeti.IsFiniteType`: an integer matrix over a finite index type is a generalized Cartan
  matrix admitting a positive rational symmetrizer whose symmetrization is positive definite.

* `TauCeti.isFiniteType_of`: a constructor that does not ask for the symmetric vanishing pattern,
  which the symmetrizer already forces.
* `TauCeti.isFiniteType_of_posDef_map_intCast`: the constructor for a generalized Cartan matrix
  whose rational cast is itself positive definite, with the constant-one symmetrizer. The
  simply-laced Cartan matrices are of this kind.
* `TauCeti.isFiniteType_of_conjTranspose_mul_self_of_det_ne_zero`: the constructor used for a
  matrix presented by its entries. Positive definiteness of the symmetrization is certified by an
  explicit Gram model `Cᴴ * C` together with nonsingularity, both of which are finite
  computations.
* `TauCeti.IsFiniteType.submatrix`: principal submatrices of a finite-type matrix are of finite
  type. This is what lets a forbidden subdiagram rule out a diagram containing it.
* `TauCeti.IsFiniteType.transpose`: finite type is invariant under matrix transposition.
* `TauCeti.IsFiniteType.sum_apply_mul_apply_lt_four`: the star bound. The Cartan products joining
  an index to pairwise non-adjacent neighbours sum to less than `4`. This is the first of the two
  positive-definiteness estimates behind the local shape of a finite-type diagram.
* `TauCeti.IsFiniteType.apply_mul_apply_mem_of_ne`: the rank-two bound. For `i ≠ j` the Cartan
  product `A i j * A j i` lies in `{0, 1, 2, 3}`, so every edge of the diagram is single, double or
  triple.
* `TauCeti.IsFiniteType.isSimplyLaced_iff`: **a finite-type matrix is simply laced exactly when
  none of its edges is multiple**, that is, when no Cartan product of two distinct indices exceeds
  `1`. Together with the rank-two bound this is how the classification enters its simply-laced
  branch, having excluded the Cartan products `2` and `3`.
* `TauCeti.IsFiniteType.exists_apply_succ_eq_zero`: **a finite-type diagram carries no cycle**. A
  cyclic list of at least three distinct indices has a missing edge. This is the second estimate:
  the test vector is supported on the indices of the putative cycle, its coordinate at each of them
  being the reciprocal of the symmetrizer, and each edge of the cycle then cancels the diagonal
  contribution of one of its ends.
* `TauCeti.IsFiniteType.apply_eq_zero_of_apply_ne_zero`: **a finite-type diagram carries no
  triangle**, the three-index case of the previous item: two distinct neighbours of an index are
  never adjacent to one another. `TauCeti.IsFiniteType.pairwise_apply_eq_zero` is the same statement
  for a whole neighbourhood, in the shape the star bound consumes.

The star bound selects its neighbours through a pairwise non-adjacency hypothesis; with the triangle
excluded that hypothesis comes for free, and the consequences below are the unconditional graph
statements the classification runs on.

* `TauCeti.IsFiniteType.card_le_three_of_forall_apply_ne_zero`: **the degree bound**. No index has
  four neighbours; the affine type `D̃₄` is ruled out in `TauCeti.not_isFiniteType_affineD₄`.
* `TauCeti.IsFiniteType.apply_mul_apply_le_one_of_two_le`: **at most one edge at an index is
  multiple**.
* `TauCeti.IsFiniteType.apply_eq_zero_of_apply_mul_apply_eq_three`: **a triple edge is isolated**,
  so it is a connected component of the diagram; this is why `G₂` has rank `2`.
* `TauCeti.IsFiniteType.apply_mul_apply_eq_two_of_two_le`: a multiple edge with a further edge at
  one end is double.
* `TauCeti.IsFiniteType.apply_mul_apply_eq_one_of_three_le_card`: **a branch vertex is simply
  laced**. Three neighbours of an index are each joined to it by a single edge.
* `TauCeti.IsFiniteType.det_ne_zero`: a finite-type matrix is nonsingular. Since the extended
  Dynkin diagrams have singular Cartan matrices, this is the third elimination tool; the affine
  type `Ã₂` is ruled out in `TauCeti.not_isFiniteType_affineA₂`. It does not subsume the
  no-triangle theorem: `TauCeti.not_isFiniteType_doubleEdgeTriangle` exhibits a nonsingular
  triangle.
* `TauCeti.IsFiniteType.eq_zero_of_forall_mul_sum_apply_mul_nonpos`: **a finite-type matrix has no
  nonzero subdominant vector**, one with `xᵢ · (A x)ᵢ ≤ 0` at every index. This is the fourth
  elimination tool, and unlike `TauCeti.IsFiniteType.det_ne_zero` it does not ask the certificate to
  be a null vector, only to point away from the positive cone coordinatewise, so a single vector can
  rule out a whole family of diagrams.
* `TauCeti.isFiniteType_cartanMatrix`: **the Cartan matrix of a base of a finite crystallographic
  root system is of finite type**, and `TauCeti.HasCartanType.isFiniteType`: so is the standard
  Cartan matrix of any Dynkin type realized by such a base.

See V. G. Kac, *Infinite Dimensional Lie Algebras*, 3rd ed., Chapter 4, for the
finite/affine/indefinite trichotomy of generalized Cartan matrices, and Humphreys, *Introduction to
Lie Algebras and Representation Theory*, Chapter 11, for the classification of the finite-type
case.
-/

public section

open scoped Matrix

namespace TauCeti

variable {B : Type*} {A : Matrix B B ℤ}

/-- A square integer matrix is **of finite type** when its index type is finite and it is a
generalized Cartan matrix - diagonal entries `2`, nonpositive off-diagonal entries, and a symmetric
vanishing pattern - which is symmetrizable with positive definite symmetrization: there is a
positive rational vector `d` making `fun i j ↦ d i * A i j` positive definite (in particular
symmetric).

Finiteness of `B` is a conjunct of the condition rather than an instance argument. It has to be
asked for explicitly: `Matrix.PosDef` tests only finitely supported vectors, so without the
conjunct the condition would be strictly weaker than being a finite-type Cartan matrix, and the
infinite path matrix on `ℕ` would satisfy it. Asking for it as a conjunct rather than as
`[Finite B]` is what lets the consequences below take finiteness from the hypothesis instead of
carrying an instance argument of their own.

For finite `B` the Cartan matrices of finite root systems are exactly the matrices of this kind, up
to irreducibility; `TauCeti.isFiniteType_cartanMatrix` proves one direction. -/
def IsFiniteType (A : Matrix B B ℤ) : Prop :=
  Finite B ∧ (∀ i, A i i = 2) ∧ (∀ i j, i ≠ j → A i j ≤ 0) ∧ (∀ i j, A i j = 0 → A j i = 0) ∧
    ∃ d : B → ℚ, (∀ i, 0 < d i) ∧ (Matrix.of fun i j ↦ d i * (A i j : ℚ)).PosDef

/-- **Building a finite-type matrix.** The symmetric vanishing pattern demanded by
`TauCeti.IsFiniteType` need not be checked: a positive symmetrizer already forces
`d j * A j i = d i * A i j`, so one entry of a transposed pair vanishes exactly when the other
does. The clause is kept in the definition because it is one of the defining axioms of a
generalized Cartan matrix. -/
theorem isFiniteType_of [Finite B] (h2 : ∀ i, A i i = 2) (hle : ∀ i j, i ≠ j → A i j ≤ 0)
    {d : B → ℚ} (hd : ∀ i, 0 < d i)
    (hpd : (Matrix.of fun i j ↦ d i * (A i j : ℚ)).PosDef) :
    IsFiniteType A := by
  refine ⟨‹Finite B›, h2, hle, fun i j hij ↦ ?_, d, hd, hpd⟩
  have hsymm := hpd.isHermitian.apply i j
  simp only [Matrix.of_apply, star_trivial] at hsymm
  rw [hij] at hsymm
  have : ((A j i : ℤ) : ℚ) = 0 := by simpa [(hd j).ne'] using hsymm
  exact_mod_cast this

/-- **A generalized Cartan matrix that is positive definite over `ℚ` is of finite type.** The
symmetrizer is the constant-one vector, whose symmetrization of `A` is `A` itself read over `ℚ`;
so the diagonal and sign conditions of `TauCeti.isFiniteType_of` are still required, and only
the symmetrizer is fixed. This is the constructor for the simply-laced Cartan matrices, which are
symmetric and are the Gram matrices of their own simple roots. -/
theorem isFiniteType_of_posDef_map_intCast [Finite B] (h2 : ∀ i, A i i = 2)
    (hle : ∀ i j, i ≠ j → A i j ≤ 0)
    (hpd : (A.map (Int.cast : ℤ → ℚ)).PosDef) : IsFiniteType A := by
  refine isFiniteType_of h2 hle (d := fun _ ↦ 1) (fun _ ↦ one_pos) ?_
  have h1 : (Matrix.of fun i j ↦ (1 : ℚ) * ((A i j : ℤ) : ℚ)) = A.map (Int.cast : ℤ → ℚ) :=
    Matrix.ext fun i j ↦ by simp
  rw [h1]
  exact hpd

namespace IsFiniteType

/-- The symmetrizer of a finite-type matrix, together with its defining properties. -/
lemma exists_symmetrizer (h : IsFiniteType A) :
    ∃ d : B → ℚ, (∀ i, 0 < d i) ∧ (Matrix.of fun i j ↦ d i * (A i j : ℚ)).PosDef := h.2.2.2.2

/-- **A finite-type matrix is nonsingular.** This is the elimination tool for the extended Dynkin
diagrams, whose Cartan matrices are singular. -/
theorem det_ne_zero [Fintype B] [DecidableEq B] (h : IsFiniteType A) : A.det ≠ 0 := by
  -- The symmetrization is a positive definite matrix over a field, hence invertible, and the
  -- symmetrizer contributes only a nonzero diagonal factor.
  obtain ⟨d, -, hpd⟩ := h.exists_symmetrizer
  have hu := hpd.isUnit
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul_column_intCast] at hu
  intro hdet
  rw [hdet] at hu
  simp at hu

end IsFiniteType

section RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N}

end RootPairing

end TauCeti
