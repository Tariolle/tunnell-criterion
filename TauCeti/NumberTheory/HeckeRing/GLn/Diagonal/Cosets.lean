/-
Copyright (c) 2024 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.Diagonal.Basic
public import TauCeti.NumberTheory.HeckeRing.One
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs


/-!
The double cosets `T(a₁,...,aₙ) = SL_n(ℤ) · diag(a₁,...,aₙ) · SL_n(ℤ)` attached to diagonal
matrices with positive integer entries, and the elementary divisor theorem for the arithmetic
Hecke triple: the map from positive divisibility chains `a₁ ∣ a₂ ∣ ⋯ ∣ aₙ` to double cosets
in `SL_n(ℤ) \ Δ / SL_n(ℤ)` is a bijection, so these classes span the Hecke ring freely.
Following [Shimura][shimura1971], §3.2.

Ported from the AINTLIB `LeanModularForms` project
([`LeanModularForms/HeckeRIngs/GLn/DiagonalCosets.lean`](https://github.com/CBirkbeck/AINTLIB),
Chris Birkbeck), on top of the matrix-level Smith normal form
`Matrix.exists_smith_normal_form_of_det_pos` and its uniqueness
`Matrix.smith_normal_form_unique`.

The diagonal element `natDiagGL` itself, `diag(a₁,...,aₙ)` in `GL_n(ℚ)`, is defined in
`TauCeti.NumberTheory.HeckeRing.GLn.Diagonal.Basic`, together with its matrix-level API.

* `IsDvdChain`: the divisibility condition `a i ∣ a j` for `i ≤ j`.
* `diagCoset`: the double coset `SL_n(ℤ) · diag(a₁,...,aₙ) · SL_n(ℤ)`.
* `diagElem`: the Hecke ring element `T(a₁,...,aₙ)`, the coset with coefficient `1`.

* `exists_diagonal_representative`: every double coset of the arithmetic Hecke triple is
  `diagCoset a` for a positive divisibility chain `a` (Smith normal form).
* `diagCoset_bijective`: positive divisibility chains biject with the double cosets.
* `diagCosetEquiv`: that bijection as an equivalence, the canonical index of the double
  cosets.
* `span_diagElem_eq_top`: the elements `T(a₁,...,aₙ)` span the Hecke ring.
* `diagElem_mul_of_mulMap_eq`: the product criterion `T(a) · T(b) = T(c)`, given that the
  coset decomposition multiplies into `T(c)` alone and does so with multiplicity at most one.
  The `GL_n` reading of `HeckeCosetModule.mul_single_single_of_mulMap_eq`, which carries the
  argument at the level of arbitrary Hecke cosets and coefficients.

* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971]
-/

public section

open Matrix Matrix.SpecialLinearGroup DoubleCoset

namespace HeckeRing.GLn

variable (n : ℕ)

section Diagonal

lemma hasIntEntries_natDiagGL (a : Fin n → ℕ) : HasIntEntries n (natDiagGL n a) := by
  by_cases h : ∀ i, 0 < a i
  · exact (hasIntEntries_iff n).mpr ⟨_, natDiagGL_coe_eq_map_intCast n a h⟩
  · rw [natDiagGL_of_not_pos n h]
    exact hasIntEntries_one n

/-- Membership in Shimura's `Δ` is unconditional: the junk value is the identity. -/
lemma natDiagGL_mem_posDetInt (a : Fin n → ℕ) : natDiagGL n a ∈ posDetInt n := by
  exact (mem_posDetInt_iff n).mpr ⟨hasIntEntries_natDiagGL n a, natDiagGL_det_pos n a⟩

end Diagonal

section DiagCoset

variable {n}

end DiagCoset

section SmithNormalForm

variable {n}

end SmithNormalForm

section ProductCriterion

variable {n}

variable [NeZero n]

end ProductCriterion

end HeckeRing.GLn
