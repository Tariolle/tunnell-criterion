/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `Matrix.transvection` and its product law are the subject of this file.
-- `TauCeti.diagGL` occurs in the conjugation statement below.
-- `TauCeti.permutationGL` occurs in the permutation-conjugation statement below.
-- `MonoidHom.noncommCoprod` packages products of commuting one-parameter subgroups.
-- `Matrix.GeneralLinearGroup.transvection` occurs in the bridge statement below.
-- Non-public: the diagonal-matrix-unit product law is used only in a proof below.

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Algebra.Group.Commutator
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Equivalence
public import Mathlib.GroupTheory.NoncommCoprod
public import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Tactic.Group
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.GroupTheory.QuotientGroup.Simple
public import Backport.Patch.Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
Mathlib's `Matrix.transvection i j c = 1 + c Eᵢⱼ` is the elementary matrix adding `c` times the
`j`-th coordinate to the `i`-th one. For `i ≠ j` it is invertible, and Mathlib packages it as
`Matrix.SpecialLinearGroup.transvection`, together with its zero, addition and inverse laws. This
file packages the invertible matrix `1 + c Eᵢⱼ` in `GL n A` as `TauCeti.transvectionUnit`, over a
possibly noncommutative ring `A`, where its inverse is `1 - c Eᵢⱼ`, and packages the resulting
one-parameter subgroup as `TauCeti.transvectionHom`. Over a commutative ring the transvection is
Mathlib's one viewed along `Matrix.SpecialLinearGroup.toGL`
(`TauCeti.toGL_transvection_eq_transvectionUnit`), and it is also Mathlib's
`Matrix.GeneralLinearGroup.transvection` (`TauCeti.transvectionUnit_eq_transvection`).

Writing `xᵢⱼ(c)` for the transvection, the relations are

* `xᵢⱼ(c) xₖₗ(d) = xₖₗ(d) xᵢⱼ(c)` whenever `j ≠ k` and `l ≠ i`;
* `⁅xᵢⱼ(c), xⱼₗ(d)⁆ = xᵢₗ(cd)` whenever `i`, `j` and `l` are distinct.

They are the **Chevalley commutator relations** of the general linear group. Reading the pair
`(i, j)` as the root `εᵢ - εⱼ` of the diagonal torus, the first covers every pair of roots whose
sum is neither a root nor zero, and the second every pair whose sum is a root:
`(εᵢ - εⱼ) + (εⱼ - εₗ)` is `εᵢ - εₗ`. In type `A` the structure constants are `±1`; the chosen
orientation in the second relation gives `1`, which is why its right-hand side is `xᵢₗ(cd)`.

The one remaining case, `xᵢⱼ(c)` against `xⱼᵢ(d)`, is deliberately absent: there the sum of the two
roots is zero, and no commutator formula in terms of a single root subgroup holds.

The opposite root subgroups nevertheless build the standard Weyl representative
`nᵢⱼ = xᵢⱼ(1) xⱼᵢ(-1) xᵢⱼ(1)`, the signed Weyl word. Over every ring it is the signed permutation
matrix `!![0, 1; -1, 0]` in the coordinates `i`, `j` and the identity elsewhere, its square is
`-1` on the plane of `i` and `j`, and the product `nᵢⱼ nₖᵢ` is the permutation matrix of a
three-cycle. The file also records its inverse and its conjugation action on the other
transvections; this is the normalizer half of the data pinning the elementary matrices against
the torus.

Over any ring, `TauCeti.diagGL_mul_transvectionUnit_mul_inv` says that conjugating a transvection
by an invertible diagonal matrix multiplies its parameter on both sides: `t xᵢⱼ(c) t⁻¹` is
`xᵢⱼ(tᵢ c tⱼ⁻¹)`. When `A` is commutative this rescales the parameter by `tᵢ tⱼ⁻¹`, the value at
`t` of the root `εᵢ - εⱼ`. Together with the two relations above these are the equations that pin
the elementary matrices against the diagonal torus.

* `TauCeti.transvectionUnit`: a transvection `1 + c Eᵢⱼ` at a pair of distinct indices, as an
  element of `GL n A` over a ring `A`; over a commutative ring it is
  `Matrix.SpecialLinearGroup.transvection` along `Matrix.SpecialLinearGroup.toGL`.
* `TauCeti.transvectionHom`: the resulting homomorphism from the additive group of `A`.
* `TauCeti.commutingTransvectionPairHom`: the product of two commuting transvection
  homomorphisms, with a shared parameter.
* `TauCeti.transvectionWeylElement`: the standard Weyl representative exchanging two indices.

* `TauCeti.toGL_transvection_eq_transvectionUnit`: over a commutative ring,
  `TauCeti.transvectionUnit` is Mathlib's special-linear transvection viewed in `GL n A`.
* `TauCeti.transvectionUnit_mem_of_adjacent`: a subgroup containing the adjacent transvections
  in both orientations contains every transvection.
* `TauCeti.commute_transvectionUnit`: transvections at index pairs that do not chain commute.
* `TauCeti.commutatorElement_transvectionUnit` and
  `TauCeti.commutatorElement_transvectionUnit_reverse`: the commutators of two chaining
  transvections in either orientation.
* `Equiv.reindexGL_transvectionUnit`: relabelling the indices sends a transvection to the
  transvection at the relabelled pair of indices.
* `TauCeti.det_transvectionUnit` and `TauCeti.transvectionUnit_injective`: a transvection has
  determinant `1`, and distinct parameters give distinct transvections.
* `TauCeti.diagGL_mul_transvectionUnit_mul_inv`: conjugation by an invertible diagonal matrix.
* `TauCeti.permutationGL_inv_mul_transvectionUnit_mul_permutationGL`: conjugation by a
  permutation matrix relabels the two indices.
* `TauCeti.map_transvectionUnit` and `TauCeti.map_transvectionWeylElement`: transvections and their
  Weyl representatives are natural in the base ring.
* `TauCeti.coe_transvectionWeylElement` and `TauCeti.coe_transvectionWeylElement_fin_two`: the
  signed Weyl word is `1 - Eᵢᵢ - Eⱼⱼ + Eᵢⱼ - Eⱼᵢ`, which in size two is `!![0, 1; -1, 0]`.
* `TauCeti.transvectionWeylElement_mul_self` and
  `TauCeti.transvectionWeylElement_fin_two_mul_self`: its square is the diagonal matrix with
  `-1` in positions `i` and `j`, which in size two is `-1`.
* `TauCeti.transvectionWeylElement_eq_diagGL_mul_permutationGL`: it is the permutation matrix of
  the transposition of `i` and `j` with its `j`-th row negated.
* `TauCeti.permutationGL_swap_mul_swap_same_eq_transvectionWeylElement_mul`: the permutation
  matrix of the three-cycle `(i j) (i k)` is `nᵢⱼ nₖᵢ`.
* `TauCeti.transvectionWeylElement_inv`: the representative for the opposite root is the inverse.
* `TauCeti.transvectionWeylElement_mul_transvectionUnit_mul_inv_self` and
  `TauCeti.transvectionWeylElement_mul_transvectionUnit_mul_inv_symm`: the reflection exchanges
  its two root subgroups and negates their parameters.
* `TauCeti.transvectionWeylElement_mul_transvectionUnit_mul_inv_left` and
  `TauCeti.transvectionWeylElement_mul_transvectionUnit_mul_inv_right`: conjugation by `nᵢⱼ`
  moves an occurrence of `j` to `i` with unchanged parameter. Applying these at the opposite root
  describes the reverse index movement by conjugation with `nᵢⱼ⁻¹`.
* `TauCeti.commute_transvectionUnit_transvectionWeylElement` and
  `TauCeti.transvectionWeylElement_mul_transvectionUnit_mul_inv_of_ne`: a transvection whose two
  indices avoid `i` and `j` commutes with `nᵢⱼ`, so conjugation by `nᵢⱼ` fixes it.
* `TauCeti.transvectionWeylElement_mul_diagGL_mul_inv`: conjugation by `nᵢⱼ` exchanges the
  two corresponding diagonal coordinates.

* R. W. Carter, *Simple Groups of Lie Type* (1972), §11.3, where these relations are the type `A`
  case of the Chevalley commutator formula.
* J. E. Humphreys, *Linear Algebraic Groups* (1975), §26.3.
-/

public section

open Matrix

open scoped commutatorElement

namespace TauCeti

universe u v

variable {n : Type*} [DecidableEq n] {A : Type u} {i j k l : n}

section Products

variable [Fintype n]

variable [CommRing A]

end Products

/-! ## Transvections as invertible matrices -/

section Ring

variable [Fintype n] [Ring A]

/-- A transvection `1 + c Eᵢⱼ` at a pair of distinct indices, as an element of `GL n A` over a
possibly noncommutative ring; its inverse is `1 - c Eᵢⱼ`. It is the value at `c` of the root
subgroup homomorphism `TauCeti.transvectionHom` attached to the root `εᵢ - εⱼ` of the diagonal
torus. -/
def transvectionUnit (hij : i ≠ j) (c : A) : GL n A where
  val := 1 + single i j c
  inv := 1 + single i j (-c)
  val_inv := by simp [add_mul, mul_add, hij.symm, add_assoc, ← single_add]
  inv_val := by simp [add_mul, mul_add, hij.symm, add_assoc, ← single_add]

/-- The matrix underlying `TauCeti.transvectionUnit` is `1 + c Eᵢⱼ`. This is the `simp` normal
form over a noncommutative ring; it has low priority so that over a commutative ring the
higher-priority `TauCeti.coe_transvectionUnit` fires first and rewrites to Mathlib's
`Matrix.transvection`, the form its transvection lemmas expect. -/
@[simp low]
theorem coe_transvectionUnit_eq_one_add_single (hij : i ≠ j) (c : A) :
    (transvectionUnit hij c : Matrix n n A) = 1 + single i j c :=
  (rfl)

/-- The inverse of a transvection negates its parameter. -/
@[simp]
theorem transvectionUnit_inv (hij : i ≠ j) (c : A) :
    (transvectionUnit hij c)⁻¹ = transvectionUnit hij (-c) :=
  Units.ext (rfl)

/-- **The Chevalley commutator relation of type `A`.** The commutator of the root subgroup elements
`xᵢⱼ(c)` and `xⱼₗ(d)`, for distinct `i`, `j` and `l`, is `xᵢₗ(cd)`: the root `εᵢ - εₗ` is the sum
of `εᵢ - εⱼ` and `εⱼ - εₗ`, and the structure constant is `1`. -/
theorem commutatorElement_transvectionUnit (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (c d : A) :
    ⁅transvectionUnit hij c, transvectionUnit hjl d⁆ = transvectionUnit hil (c * d) := by
  ext : 1
  simp only [commutatorElement_def, Units.val_mul, transvectionUnit_inv,
    coe_transvectionUnit_eq_one_add_single, ← single_neg]
  simp [add_mul, mul_add, hij.symm, hjl.symm, hil.symm]
  abel

/-! ## Weyl elements -/

/-! ## Conjugation by invertible diagonal matrices -/

end Ring

variable [CommRing A]

section Unit

variable [Fintype n]

/-- Viewing a special-linear transvection in the general linear group gives
`TauCeti.transvectionUnit`. -/
theorem toGL_transvection_eq_transvectionUnit (hij : i ≠ j) (c : A) :
    SpecialLinearGroup.toGL (SpecialLinearGroup.transvection hij c) =
      transvectionUnit hij c :=
  Units.ext (rfl)

/-- A transvection has determinant one, so the root subgroup lands in `SLₙ`. -/
@[simp]
theorem det_transvectionUnit (hij : i ≠ j) (c : A) :
    Matrix.GeneralLinearGroup.det (transvectionUnit hij c) = 1 := by
  rw [← toGL_transvection_eq_transvectionUnit]
  exact SpecialLinearGroup.coeToGL_det _

end Unit

/-! ## Naturality in the base ring -/

section Map

variable [Fintype n] {B : Type v} [CommRing B]

end Map

/-! ## Conjugation by the diagonal torus -/

section Torus

variable {N : ℕ} {i j : Fin N}

end Torus

end TauCeti

namespace Equiv

open TauCeti

variable {n m : Type*} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m] {A : Type*} [Ring A]
  {i j : n}

/-- Relabelling the indices sends an elementary matrix to the elementary matrix with the same
parameter at the relabelled pair of indices. -/
theorem reindexGL_transvectionUnit (e : n ≃ m) (hij : i ≠ j) (a : A) :
    e.reindexGL A (transvectionUnit hij a) = transvectionUnit (e.injective.ne hij) a := by
  ext : 1
  simp [coe_transvectionUnit_eq_one_add_single, submatrix_add, submatrix_single_equiv,
    submatrix_one_equiv]

end Equiv

namespace TauCeti

section Permutation

variable {n : Type*} [DecidableEq n]

end Permutation

end TauCeti

namespace RingHom

open TauCeti

variable {A B n : Type*} [Ring A] [Ring B] [Fintype n] [DecidableEq n]

/-- Applying a ring homomorphism entrywise to a transvection applies it to the coefficient.
This holds for noncommutative rings as well. -/
@[simp]
theorem unitsMap_mapMatrix_transvectionUnit (f : A →+* B) {i j : n} (hij : i ≠ j) (a : A) :
    Units.map (f.mapMatrix (m := n) : Matrix n n A →* Matrix n n B)
      (transvectionUnit hij a) = transvectionUnit hij (f a) := by
  ext r s
  simp [Matrix.single_apply, Matrix.one_apply]
  split_ifs <;> simp_all

end RingHom
