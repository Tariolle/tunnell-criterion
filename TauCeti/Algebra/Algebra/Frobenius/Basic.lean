/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.Algebra.Module.Injective
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.RingTheory.Finiteness.Projective
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective
public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs


/-!
Let `A` be an algebra over a commutative ring `k`. A linear functional `φ : A →ₗ[k] k` is a
**Frobenius functional** when the bilinear form `(a, b) ↦ φ (a * b)` is nondegenerate, and a
**symmetric Frobenius functional** when moreover `φ (a * b) = φ (b * a)`. A finite-dimensional
algebra over a field carrying a Frobenius functional is a Frobenius algebra; carrying a symmetric
one, a symmetric algebra. Frobenius algebras are the basic examples of self-injective algebras,
whose stable module categories are the first examples of stable categories of Frobenius exact
categories.

For `A` finite-dimensional over a field this file proves the standard characterizations.

* Nondegeneracy on one side already implies nondegeneracy on the other, and a Frobenius functional
  makes `(a, b) ↦ φ (a * b)` a perfect pairing.
* The existence of a Frobenius functional is equivalent to an isomorphism of right `A`-modules
  `A ≅ A⁺` between the regular module and the `k`-dual `A⁺ = Module.Dual k A`, on which `A` acts on
  the right by `(ψ · c) b = ψ (c * b)`. That right action is written with Mathlib's domain action
  `DomMulAct.mk c • ψ`. The isomorphism attached to `φ` is `a ↦ φ (a * ·)`, and conversely an
  isomorphism `e` recovers the functional `e 1`. These two constructions are inverse to each other,
  so Frobenius functionals and such isomorphisms correspond one to one.
* A Frobenius functional determines its **Nakayama automorphism** `ν`, the unique map with
  `φ (a * b) = φ (b * ν a)`; it is a `k`-algebra automorphism, and it is the identity exactly when
  `φ` is symmetric.
* A Frobenius algebra is self-injective on both sides: `A` is injective as a left and as a right
  module over itself.

The trace of square matrices is the basic example; see `TauCeti.Algebra.Algebra.Frobenius.Matrix`.

* `LinearMap.IsFrobeniusFunctional`: the form `(a, b) ↦ φ (a * b)` is nondegenerate.
* `LinearMap.IsSymmetricFrobeniusFunctional`: a Frobenius functional with `φ (a * b) = φ (b * a)`.
* `LinearMap.IsFrobeniusFunctional.toDualEquiv`: the isomorphism `A ≅ A⁺` of right `A`-modules
  attached to a Frobenius functional on a finite-dimensional algebra.
* `TauCeti.frobeniusFunctionalEquivDualEquiv`: the resulting bijection between Frobenius
  functionals and isomorphisms `A ≅ A⁺` of right `A`-modules.
* `LinearMap.IsFrobeniusFunctional.nakayamaAut`: the Nakayama automorphism of a Frobenius
  functional on a finite-dimensional algebra.

* `LinearMap.IsFrobeniusFunctional.of_left`, `LinearMap.IsFrobeniusFunctional.of_right`: in finite
  dimension one-sided nondegeneracy suffices.
* `LinearMap.exists_isFrobeniusFunctional_iff`: a Frobenius functional exists if and only if the
  regular right module is isomorphic to the dual.
* `LinearMap.IsFrobeniusFunctional.apply_mul_nakayamaAut` and
  `LinearMap.IsFrobeniusFunctional.coe_nakayamaAut_eq`: the defining identity of the Nakayama
  automorphism and its uniqueness.
* `LinearMap.IsFrobeniusFunctional.nakayamaAut_eq_refl_iff`: the Nakayama automorphism is trivial
  if and only if the functional is symmetric.
* `LinearMap.IsFrobeniusFunctional.moduleInjective_self` and
  `LinearMap.IsFrobeniusFunctional.moduleInjective_op_self`: a Frobenius algebra is left and right
  self-injective.

* T. Y. Lam, *Lectures on modules and rings*, Section 16 (Frobenius and symmetric algebras, the
  Nakayama automorphism, self-injectivity).
* A. Skowroński, K. Yamagata, *Frobenius algebras I*, Chapter IV, Section 2.
-/

public section

open Function

universe u v

namespace LinearMap

section CommSemiring

variable {k : Type v} [CommSemiring k] {A : Type u} [Semiring A] [Algebra k A]
  {φ : A →ₗ[k] k}

/-- A linear functional `φ` on a `k`-algebra `A` is a **Frobenius functional** when the bilinear
form `(a, b) ↦ φ (a * b)` is nondegenerate: `φ (a * b) = 0` for all `b` forces `a = 0`, and
`φ (a * b) = 0` for all `a` forces `b = 0`. -/
def IsFrobeniusFunctional (φ : A →ₗ[k] k) : Prop :=
  ((mul k A).compr₂ φ).Nondegenerate

end CommSemiring

section Ring

variable {k : Type v} [CommSemiring k] {A : Type u} [Ring A] [Algebra k A] {φ : A →ₗ[k] k}

end Ring

section Projective

variable {k : Type v} [CommSemiring k] {A : Type u} [Semiring A] [Algebra k A]
  [Module.Projective k A]

end Projective

end LinearMap

/-! ### Finite-dimensional algebras -/

section FiniteDimensional

variable {k : Type v} [Field k] {A : Type u} [Ring A] [Algebra k A] [FiniteDimensional k A]
  {φ : A →ₗ[k] k}

namespace LinearMap

/-- In finite dimension, nondegeneracy of `(a, b) ↦ φ (a * b)` in the first variable suffices. -/
theorem IsFrobeniusFunctional.of_left
    (h : ∀ a : A, (∀ b, φ (a * b) = 0) → a = 0) : φ.IsFrobeniusFunctional :=
  LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft fun a ha => h a fun b => by simpa using ha b

/-- A Frobenius functional on a finite-dimensional algebra makes `(a, b) ↦ φ (a * b)` a perfect
pairing. -/
theorem IsFrobeniusFunctional.isPerfPair (hφ : φ.IsFrobeniusFunctional) :
    ((LinearMap.mul k A).compr₂ φ).IsPerfPair :=
  .of_injective (LinearMap.ker_eq_bot.mp (LinearMap.separatingLeft_iff_ker_eq_bot.mp hφ.1))
    (LinearMap.ker_eq_bot.mp (LinearMap.separatingLeft_iff_ker_eq_bot.mp hφ.2))

/-! ### Frobenius functionals and the dual module -/

end LinearMap

namespace TauCeti

end TauCeti

namespace LinearMap

/-! ### The Nakayama automorphism -/

section Nakayama

variable (hφ : φ.IsFrobeniusFunctional)
include hφ

end Nakayama

/-! ### Self-injectivity -/

section SelfInjective

end SelfInjective

end LinearMap

end FiniteDimensional
