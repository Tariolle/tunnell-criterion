/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.NumberTheory.HeckeRing.Commutativity
public import TauCeti.NumberTheory.HeckeRing.GLn.Diagonal.Cosets
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transpose


/-!
Transposition `ξ ↦ ᵗξ` is an anti-automorphism of `GL_n(ℚ)` preserving both `SL_n(ℤ)` and
the submonoid `Δ` of integral matrices of positive determinant, so it restricts to a
`HeckeAntiInvolution` of the arithmetic Hecke datum. Every double coset has a diagonal
representative and transposition fixes a diagonal matrix, so the involution it induces on
`SL_n(ℤ) \ Δ / SL_n(ℤ)` is the identity. Shimura's Proposition 3.8 then applies: the
integral Hecke ring of `GL_n` is commutative.

* `HeckeRing.GLn.transposeAntiInvolution`: the induced `HeckeAntiInvolution` of `(Δ, SL_n(ℤ))`.

* `HeckeRing.GLn.transposeAntiInvolution_onHeckeCoset_eq_self`: transposition fixes every
  double coset.
* `HeckeRing.GLn.commSemiringHeckeRing`: **Shimura's Proposition 3.8 for `GL_n`** — the
  Hecke ring is commutative over any commutative semiring of coefficients, with
  `HeckeRing.GLn.commSemiringIntegralHeckeRing` the integral case.

* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  Proposition 3.8.

Ported from the AINTLIB `LeanModularForms` project
([`LeanModularForms/HeckeRIngs/GLn/TransposeAntiInvolution.lean`](https://github.com/CBirkbeck/AINTLIB),
Chris Birkbeck).
-/

public section

open Matrix Matrix.SpecialLinearGroup HeckeRing HeckeCosetModule

namespace HeckeRing.GLn

variable (n : ℕ)

/-- Transposition fixes every diagonal matrix, including the junk value `1` taken when
some entry vanishes. -/
@[simp] lemma transposeMulEquiv_natDiagGL (a : Fin n → ℕ) :
    (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin n) (natDiagGL n a)).unop =
      natDiagGL n a := by
  by_cases ha : ∀ i, 0 < a i
  · exact Units.ext (by simp [natDiagGL_coe n a ha])
  · rw [natDiagGL_of_not_pos n ha]
    exact Units.ext (by simp)

end HeckeRing.GLn
