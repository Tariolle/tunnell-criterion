/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import TauCeti.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs


/-!
Away from characteristic two a bilinear form cannot be both symmetric and alternating without
being zero: alternation at `x + y` gives `B x y + B y x = 0`, symmetry turns this into
`2 * B x y = 0`, and cancelling the `2` leaves `B x y = 0`.

That cancellation is all the hypothesis on the scalars there is: `2` has to be regular, and nothing
is asked of any other element, so the statement covers commutative semirings, and rings with zero
divisors elsewhere.  Over a field, or over any domain, `(IsRegular.of_ne_zero h).left` supplies the
hypothesis from `h : (2 : R) ≠ 0`.

A bilinear map with additively torsion-free values, such as an integral intersection form,
vanishes on elements of finite additive order, so its values depend on each argument only modulo
torsion. In particular, for a hyperbolic pair `v, t` of a `ℤ`-valued form (`v · v = t · t = 0`,
`v · t = t · v = 1`), every class `a v + c t` modulo torsion has square `2ac`, so the form is even
when `v, t` span modulo torsion.

For a left-separating alternating bilinear map on a module with a two-element basis, its value
on that basis has trivial scalar annihilator. This holds over any commutative semiring and for
maps valued in an arbitrary module.

* `LinearMap.BilinForm.IsAlt.add_flip_eq_zero`: an alternating form and its flip sum to zero.
* `TauCeti.BilinForm.eq_zero_of_isSymm_of_isAlt`: a symmetric alternating form over a commutative
  semiring in which `2` is regular is zero.
* `TauCeti.BilinForm.nondegenerate_smul_iff`: scalar multiplication by a regular element
  preserves nondegeneracy.
* `TauCeti.BilinForm.nondegenerate_neg_iff`: negating a bilinear form preserves nondegeneracy.
* `Module.Basis.dualBasis_smul_apply`: the dual basis of a scalar multiple of a form.
* `LinearMap.BilinForm.restrict_eq_compl₁₂`: restriction is pullback along inclusion.
* `LinearMap.BilinForm.anisotropic_toQuadraticMap_iff`: anisotropy is diagonal vanishing
  only at zero.
* `LinearMap.BilinForm.nondegenerate_of_anisotropic`: an anisotropic diagonal implies
  nondegeneracy without symmetry.
* `LinearMap.BilinForm.anisotropic_toQuadraticMap_compl₁₂`: injective pullback preserves
  anisotropy of the diagonal.
* `LinearMap.BilinForm.anisotropic_toQuadraticMap_restrict`: an anisotropic form stays anisotropic
  on every submodule.
* `LinearMap.BilinForm.inf_eq_bot_of_forall_apply_self_eq_zero`: a subspace on which the diagonal
  has no nonzero zeros meets every subspace of isotropic vectors trivially.
* `LinearMap.BilinForm.compLeft_eq_comp`, `LinearMap.BilinForm.flip_eq_linearMap_flip`:
  `B.compLeft f` and `B.flip` as the corresponding operations on bilinear maps.
* `LinearMap.BilinForm.exists_transpose`: a nondegenerate form on a finite-dimensional space has
  a linear automorphism `τ` with `B (τ x) y = B y x`.
* `IsSMulRegular.isSymm_smul_iff`: rescaling by a scalar acting injectively on `R`
  preserves and reflects symmetry.
* `LinearMap.BilinForm.exists_smul_eq_of_forall_dvd`: a form all of whose values are divisible
  by a regular element `a` is `a` times a form.
* `LinearMap.BilinForm.eq_of_smul_eq`: rescaling by a left-regular element determines a bilinear
  form uniquely.
* `LinearMap.BilinForm.IsRefl.compl₁₂`: pullback preserves reflexivity.
* `LinearMap.BilinForm.IsSymm.compl₁₂`: pullback preserves symmetry.
* `LinearMap.BilinForm.IsSymm.apply_add_self`: polarization of a symmetric bilinear form.
* `LinearMap.BilinForm.IsSymm.apply_toDual_symm_comm`: the inverse `V* → V` of a symmetric
  nondegenerate form is symmetric.
* `LinearMap.BilinForm.IsAlt.exists_sub_flip_eq`: on a projective module every alternating form
  is `B - B.flip` for some form `B`, in every characteristic.
* `LinearMap.apply_eq_apply_of_isOfFinAddOrder_sub_left`,
  `LinearMap.apply_eq_apply_of_isOfFinAddOrder_sub_right`: a bilinear map with additively
  torsion-free values sees each argument only modulo elements of finite additive order.
* `LinearMap.BilinForm.apply_self_eq_two_mul_mul_of_isOfFinAddOrder_sub`: `x · x = 2ac` for
  `x = a v + c t` modulo torsion, where `v, t` is a hyperbolic pair of a `ℤ`-valued form.
* `LinearMap.IsRefl.apply_eq_zero_of_mem_ker`: a vector in the kernel of a reflexive form is
  orthogonal to every vector on either side.
* `LinearMap.BilinForm.even_apply_self_of_isOfFinAddOrder_span`: a `ℤ`-valued form spanned modulo
  torsion by a hyperbolic pair is even.
* `LinearMap.IsAlt.eq_zero_of_smul_apply_basis_eq_zero`: the value of a left-separating
  alternating bilinear map on a two-element basis has trivial scalar annihilator.
* `LinearMap.IsAlt.apply_smul_add_smul`: an alternating bilinear map on two combinations of a
  pair of vectors is the determinant of the coefficient matrix times its value on the pair, and
  `LinearMap.IsAlt.apply_smul_add_smul_det` its form with coefficients the columns of an
  endomorphism of `R × R`.
-/

public section

namespace LinearMap.IsAlt

/-- The value of a left-separating alternating bilinear map on a two-element basis has trivial
scalar annihilator, over any commutative semiring. -/
theorem eq_zero_of_smul_apply_basis_eq_zero {R M N : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (b : Module.Basis (Fin 2) R M) {ω : M →ₗ[R] M →ₗ[R] N} (halt : ω.IsAlt)
    (hω : ω.SeparatingLeft) {r : R} (hr : r • ω (b 0) (b 1) = 0) : r = 0 := by
  have hb : r • b 0 = 0 := hω _ fun y ↦ by
    conv_lhs => rw [← b.sum_repr y]
    simp only [Fin.sum_univ_two, map_add, map_smul, LinearMap.smul_apply, halt (b 0), hr, smul_zero,
      add_zero]
  simpa using congr(b.repr $hb 0)

end LinearMap.IsAlt

namespace LinearMap.BilinForm

end LinearMap.BilinForm

namespace LinearMap.BilinForm.IsRefl

end LinearMap.BilinForm.IsRefl

namespace LinearMap.BilinForm.IsSymm

/-- Polarization of a symmetric bilinear form over a commutative semiring. -/
theorem apply_add_self {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] {B : LinearMap.BilinForm R M} (hB : B.IsSymm) (x y : M) :
    B (x + y) (x + y) = B x x + B y y + 2 * B x y := by
  simp only [map_add, LinearMap.add_apply, hB.eq y x]
  ring

end LinearMap.BilinForm.IsSymm

namespace LinearMap.BilinForm.IsAlt

end LinearMap.BilinForm.IsAlt

namespace LinearMap

variable {R M N P : Type*} [CommSemiring R] [AddCommGroup P] [IsAddTorsionFree P] [Module R P]

end LinearMap

namespace LinearMap.BilinForm

variable {H : Type*} [AddCommGroup H] [Module ℤ H] {B : LinearMap.BilinForm ℤ H} {v t x : H}
  {a c : ℤ}

end LinearMap.BilinForm

namespace TauCeti

open LinearMap (BilinForm)

namespace BilinForm

/-- A scalar multiple of a bilinear form by a regular element is nondegenerate if and only if
the original form is nondegenerate. -/
@[simp]
theorem nondegenerate_smul_iff {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] {B : BilinForm R M} {c : R} (hc : IsRegular c) :
    (c • B).Nondegenerate ↔ B.Nondegenerate := by
  -- `c • B` and `B` vanish at the same pairs, since `c` is regular
  have h (x y : M) : (c • B) x y = 0 ↔ B x y = 0 := by
    simp only [LinearMap.smul_apply, smul_eq_mul, hc.left.mul_left_eq_zero_iff]
  simp only [LinearMap.Nondegenerate, LinearMap.SeparatingLeft, LinearMap.SeparatingRight, h]

end BilinForm

end TauCeti

namespace Module.Basis

end Module.Basis
