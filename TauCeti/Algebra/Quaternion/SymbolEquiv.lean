/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Discriminant
public import Mathlib.Algebra.QuaternionBasis
import Mathlib.Tactic.LinearCombination
public import Backport.Patch.Mathlib.Algebra.QuadraticAlgebra.Discriminant
public import Backport.Patch.Mathlib.Algebra.Quaternion


/-!
This file proves the quaternion-symbol rescaling relations by changing the standard
generators. `TauCeti.QuaternionAlgebra.normMulEquiv` identifies `ℍ[R,a,b,N(z) c]` with
`ℍ[R,a,b,c]` for a unit `z = x + y ω` of `QuadraticAlgebra R a b`, by sending `j` to
`(x + y i) j`. For a scalar unit `u`, whose norm is `u²`, this gives
`TauCeti.QuaternionAlgebra.rescaleJEquiv`, identifying `ℍ[R,a,b,u²c]` with `ℍ[R,a,b,c]` by
sending `j` to `u j`. Its first-parameter counterpart `TauCeti.QuaternionAlgebra.rescaleIEquiv`
is obtained from it using Mathlib's `QuaternionAlgebra.swapEquiv`, whose formulas on the
standard generators are recorded here as well.

Completing the square gives the general change of generators
`TauCeti.QuaternionAlgebra.completeSquareEquiv`, identifying `ℍ[R,a,b,c]` with
`ℍ[R,QuadraticAlgebra.discr a b,0,c]` when `2` is invertible.

These equivalences are defined through `QuaternionAlgebra.Basis.liftHom`, Mathlib's universal
property for quaternion algebras.  The formulas on `i`, `j`, and `k` are exposed as simplification
lemmas, so later proofs can use these equivalences without unfolding their construction.

* T. Y. Lam, *Introduction to Quadratic Forms over Fields*, Chapter III, §2.11.
-/

public section

open scoped Quaternion

namespace TauCeti

variable {R : Type*} [CommRing R]
section CompleteSquare

variable [Invertible (2 : R)]

end CompleteSquare

section Norm

/-- The basis of `ℍ[R,a,b,c]` of type `(a, b, d)` obtained by multiplying `j` and `k` on the left
by the image of `w` under `ω ↦ i`, for `w : QuadraticAlgebra R a b` with `N(w) c = d`. -/
private def normMulBasis (a b c d : R) (w : QuadraticAlgebra R a b) (h : w.norm * c = d) :
    QuaternionAlgebra.Basis ℍ[R,a,b,c] a b d where
  i := ⟨0, 1, 0, 0⟩
  j := ⟨0, 0, w.re, w.im⟩
  k := ⟨0, 0, a * w.im, w.re + b * w.im⟩
  i_mul_i := by ext <;> simp
  j_mul_j := by
    subst h
    ext <;> simp [QuadraticAlgebra.norm_def] <;> ring
  i_mul_j := by ext <;> simp
  j_mul_i := by ext <;> simp

/-- The lift of `normMulBasis` in coordinates. -/
private theorem normMulBasis_liftHom_apply {a b c d : R} {w : QuadraticAlgebra R a b}
    (h : w.norm * c = d) (x : ℍ[R,a,b,d]) :
    (normMulBasis a b c d w h).liftHom x =
      ⟨x.re, x.imI, x.imJ * w.re + x.imK * (a * w.im),
        x.imJ * w.im + x.imK * (w.re + b * w.im)⟩ := by
  ext <;> simp [normMulBasis, QuaternionAlgebra.Basis.lift]

/-- Multiplying `j` first by `w'` and then by `w` multiplies it by `w' w`, so the two lifts are
mutually inverse when `w' w = 1`. -/
private theorem normMulBasis_liftHom_comp_liftHom {a b c d : R} {w w' : QuadraticAlgebra R a b}
    (h : w.norm * c = d) (h' : w'.norm * d = c) (hw : w' * w = 1) :
    (normMulBasis a b c d w h).liftHom.comp (normMulBasis a b d c w' h').liftHom =
      AlgHom.id R _ := by
  have hre := congrArg QuadraticAlgebra.re hw
  have him := congrArg QuadraticAlgebra.im hw
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_one,
    QuadraticAlgebra.im_one] at hre him
  ext <;> simp only [AlgHom.comp_apply, AlgHom.id_apply, normMulBasis_liftHom_apply,
      QuaternionAlgebra.Basis.i_self, QuaternionAlgebra.Basis.j_self] <;>
    first | ring1 | linear_combination hre | linear_combination him

/-- The norm-rescaling equivalence, with the last parameter `d = N(z) c` of its source given
up to propositional equality. -/
private def normMulEquivOfEq (a b c d : R) (z : (QuadraticAlgebra R a b)ˣ)
    (h : (z : QuadraticAlgebra R a b).norm * c = d) : ℍ[R,a,b,d] ≃ₐ[R] ℍ[R,a,b,c] :=
  AlgEquiv.ofAlgHom (normMulBasis a b c d z h).liftHom
    (normMulBasis a b d c (↑z⁻¹ : QuadraticAlgebra R a b)
      (by rw [← h, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul])).liftHom
    (normMulBasis_liftHom_comp_liftHom _ _ z.inv_mul)
    (normMulBasis_liftHom_comp_liftHom _ _ z.mul_inv)

variable (a b c : R) (z : (QuadraticAlgebra R a b)ˣ)

/-- **Norm rescaling of the last quaternion parameter.** For a unit `z = x + y ω` of the
quadratic algebra `QuadraticAlgebra R a b`, where `ω² = a + b ω`, sending `j` to `(x + y i) j`
gives an `R`-algebra equivalence `ℍ[R,a,b,N(z) c] ≃ₐ[R] ℍ[R,a,b,c]`. In particular, the
quaternion symbol `(a, c) = ℍ[R,a,0,c]` depends on `c` only up to norms of units of
`R[√a] = QuadraticAlgebra R a 0`. Its special case for a scalar unit, whose norm is its square,
is `TauCeti.QuaternionAlgebra.rescaleJEquiv`. -/
def QuaternionAlgebra.normMulEquiv :
    ℍ[R,a,b,(z : QuadraticAlgebra R a b).norm * c] ≃ₐ[R] ℍ[R,a,b,c] :=
  normMulEquivOfEq a b c _ z rfl

end Norm

section Rescale

end Rescale

end TauCeti
