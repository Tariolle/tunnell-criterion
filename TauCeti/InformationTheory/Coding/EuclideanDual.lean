/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.FieldTheory.Finiteness
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.FiniteDimensional.Basic


/-!
A linear code on a finite coordinate type is a submodule of the corresponding function space.
Its Euclidean dual consists of the words whose dot product with every codeword vanishes. This
file gives that construction its order-theoretic API: Euclidean duality is a Galois connection
with the order dual (`Submodule.euclideanDual_gc`), and over a field it is an inclusion-reversing
involution (`Submodule.euclideanDualOrderIso`). The dimensions of a code and its dual add to the
number of coordinates, and over a finite field their cardinalities multiply to the cardinality of
the whole word space; in particular, the Euclidean dual of a hyperplane is spanned by any nonzero
orthogonal vector (`Submodule.euclideanDual_eq_span_singleton`), which cuts out the hyperplane by a
single dot-product equation (`Submodule.mem_iff_dotProduct_eq_zero_of_finrank_add_one`).

A code is self-orthogonal when it lies in its Euclidean dual and self-dual when it equals it.
These are predicates on the code itself rather than a new bundled type, so the full `Submodule`
API stays available. Over a field, a self-orthogonal code has at most half the ambient dimension,
with equality exactly for self-dual codes.

The dot-product convention and the resulting Euclidean dual follow Huffman and Pless,
*Fundamentals of Error-Correcting Codes*, §§1.2–1.4.
-/

public section

namespace Submodule

open Matrix Module
open LinearMap (BilinForm)
open TauCeti

variable {R ι : Type*} [CommSemiring R] [Fintype ι]

/-- The Euclidean dual of a linear code: its orthogonal complement for the standard dot product. -/
def euclideanDual (C : _root_.Submodule R (ι → R)) : _root_.Submodule R (ι → R) :=
  LinearMap.BilinForm.orthogonal (dotProductBilin R R) C

/-- Membership in the Euclidean dual means having zero dot product with every codeword. -/
@[simp]
theorem mem_euclideanDual {C : _root_.Submodule R (ι → R)} {y : ι → R} :
    y ∈ euclideanDual C ↔ ∀ x ∈ C, x ⬝ᵥ y = 0 := by
  simp only [euclideanDual, LinearMap.BilinForm.mem_orthogonal_iff,
    dotProductBilin_apply_apply]

/-- Orthogonality of two codes is symmetric. -/
theorem le_euclideanDual_comm {C D : Submodule R (ι → R)} :
    C ≤ euclideanDual D ↔ D ≤ euclideanDual C := by
  have hflip :
      (dotProductBilin R R : BilinForm R (ι → R)).flip = dotProductBilin R R :=
    LinearMap.BilinForm.isSymm_iff_flip.mp
      (isSymm_dotProductBilin (R := R) (ι := ι))
  simpa only [euclideanDual, LinearMap.BilinForm.orthogonal, hflip] using
    (Submodule.le_orthogonalBilin_flip_iff_le_orthogonalBilin
      (B := dotProductBilin R R) (S := C) (T := D))

/-- The dual of the whole word space is the zero code. -/
@[simp]
theorem euclideanDual_top_eq_bot :
    euclideanDual (⊤ : Submodule R (ι → R)) = ⊥ :=
  by simpa only [euclideanDual] using
    LinearMap.BilinForm.orthogonal_top_eq_bot
      (B := dotProductBilin R R) (dotProductBilin_isPerfPair R ι).nondegenerate

/-! ### Self-orthogonal and self-dual codes -/

variable {C D : Submodule R (ι → R)}

section Field

variable {K : Type*} [Field K]




/-- Taking the Euclidean dual twice recovers the original code. -/
@[simp]
theorem euclideanDual_euclideanDual (C : Submodule K (ι → K)) :
    euclideanDual (euclideanDual C) = C := by
  simpa only [euclideanDual] using
    LinearMap.BilinForm.orthogonal_orthogonal
      (B := dotProductBilin K K) (dotProductBilin_isPerfPair K ι).nondegenerate
        (isSymm_dotProductBilin (R := K) (ι := ι)).isRefl C
variable (ι K) in
open OrderDual in
/-- Over a field, Euclidean duality is an inclusion-reversing involution of the lattice of
codes. -/
def euclideanDualOrderIso : Submodule K (ι → K) ≃o (Submodule K (ι → K))ᵒᵈ where
  toFun C := toDual (euclideanDual C)
  invFun C := euclideanDual (ofDual C)
  left_inv C := by simp only [ofDual_toDual, euclideanDual_euclideanDual]
  right_inv C := by simp only [euclideanDual_euclideanDual, toDual_ofDual]
  map_rel_iff' {C D} := by
    simp only [Equiv.coe_fn_mk, toDual_le_toDual]
    rw [le_euclideanDual_comm, euclideanDual_euclideanDual]

/-- The order isomorphism sends a code to its Euclidean dual. -/
@[simp]
theorem euclideanDualOrderIso_apply (C : Submodule K (ι → K)) :
    euclideanDualOrderIso ι K C = OrderDual.toDual (euclideanDual C) := by
  rfl

/-- The inverse of the order isomorphism is again Euclidean duality. -/
@[simp]
theorem euclideanDualOrderIso_symm_apply (C : (Submodule K (ι → K))ᵒᵈ) :
    (euclideanDualOrderIso ι K).symm C = euclideanDual (OrderDual.ofDual C) := by
  rfl


end Field

end Submodule
