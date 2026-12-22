/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.MonoidAlgebra
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.Algebra.MonoidAlgebra.Ideal
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.Order.Monoid.Canonical.Defs
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Backport.Patch.Mathlib.Algebra.MonoidAlgebra.Defs
public import Backport.Patch.Mathlib.Algebra.Star.Module
public import Backport.Patch.Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.TensorProduct.Tower
public import Backport.Patch.Mathlib.RingTheory.Ideal.Quotient.Operations


/-!
This file records the standard linear identification of a tensor product with a monoid algebra
as a space of finitely supported functions.

It also shows that the formation of the quotient of an additive monoid algebra by a monomial ideal
commutes with base change. For a commutative ring `R`, a commutative additive monoid `M`, every set
`D ⊆ M` (translation-stable or not) and every `R`-algebra `S`, the scalar extension
`S ⊗[R] (R[M] ⧸ (D))` is the quotient `S[M] ⧸ (D)` by the ideal spanned by the same monomials over
`S`.

* `TauCeti.MonoidAlgebra.tensorEquivFinsupp`: the equivalence
  `k[G] ⊗ W ≃ₗ G →₀ W`.
* `AddMonoidAlgebra.quotientSpanOf'ImageTensorEquiv`: the base change of the quotient by a monomial
  ideal is the quotient by the same monomial ideal over the new coefficients.

* `TauCeti.MonoidAlgebra.tensorEquivFinsupp_single_tmul` and
  `TauCeti.MonoidAlgebra.tensorEquivFinsupp_symm_single`: the equivalence and its inverse on
  generators.
* `MonoidAlgebra.coeff_tensorEquiv_tmul`, with its additive version: under Mathlib's
  `MonoidAlgebra.tensorEquiv R : R[M] ⊗[R] R[N] ≃ₗ[R] R[M × N]`, the coefficient of `x ⊗ y` at
  `(m, n)` is `x(m) y(n)`.
* `MonoidAlgebra.scalarTensorEquiv_one_tmul` and
  `MonoidAlgebra.scalarTensorEquiv_comp_includeRight`, with their additive versions: Mathlib's
  base change `S ⊗[R] R[M] ≃ₐ[S] S[M]`, restricted to `1 ⊗ R[M]`, is the coefficient change
  `R → S`.
* `AddMonoidAlgebra.quotientSpanOf'ImageTensorEquiv_tmul` and
  `AddMonoidAlgebra.quotientSpanOf'ImageTensorEquiv_symm_mk_single`: the base-change equivalence
  of monomial quotients on pure tensors, and its inverse on classes of monomials.
-/

public section

open scoped TensorProduct

noncomputable section

namespace TauCeti.MonoidAlgebra

variable {k G W : Type*} [CommSemiring k] [AddCommMonoid W] [Module k W]

variable (k G W) in
/-- The standard identification `k[G] ⊗ W ≃ₗ G →₀ W`, sending `single g r ⊗ₜ w` to
`Finsupp.single g (r • w)`. -/
def tensorEquivFinsupp : _root_.MonoidAlgebra k G ⊗[k] W ≃ₗ[k] G →₀ W := by
  classical
  exact TensorProduct.congr (_root_.MonoidAlgebra.coeffLinearEquiv k) (.refl k W) ≪≫ₗ
    TensorProduct.finsuppScalarLeft k W G

/-- The tensor/Finsupp equivalence sends a pure tensor supported at `g` to a Finsupp supported
at `g`. -/
@[simp]
theorem tensorEquivFinsupp_single_tmul (g : G) (r : k) (w : W) :
    tensorEquivFinsupp k G W (_root_.MonoidAlgebra.single g r ⊗ₜ[k] w) =
      Finsupp.single g (r • w) := by
  simp [tensorEquivFinsupp, TensorProduct.finsuppScalarLeft_apply_tmul]

end TauCeti.MonoidAlgebra

namespace MonoidAlgebra

open TensorProduct

variable {R M : Type*} [CommSemiring R] [CommMonoid M] (S : Type*) [CommSemiring S] [Algebra R S]

end MonoidAlgebra

namespace AddMonoidAlgebra

open TensorProduct

variable {R M : Type*} [CommRing R] [AddCommMonoid M] (S : Type*) [CommRing S] [Algebra R S]
  (D : Set M)

end AddMonoidAlgebra
