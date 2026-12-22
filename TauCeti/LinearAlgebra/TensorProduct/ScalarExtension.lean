/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Backport.Patch.Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Backport.Patch.Mathlib.Algebra.Ring.GeomSum
public import Backport.Patch.Mathlib.Algebra.Star.Module
public import Backport.Patch.Mathlib.Data.Matrix.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.TensorProduct.Tower
public import Backport.Patch.Mathlib.RingTheory.Ideal.Quotient.Operations
public import Backport.Patch.Mathlib.SetTheory.Ordinal.Arithmetic


/-!
A flat module embeds in its scalar extension along a faithful semiring algebra. The map
`m ↦ 1 ⊗ m` identifies it with the submodule of unit pure tensors, which is free whenever the
original module is free. For a module with a basis, this submodule is the span over the original
semiring of the base-changed basis.

The canonical identification `(E ⊗[K] L) ⊗[L] V ≃ E ⊗[K] V` is linear over `E`, although
`L` acts on the right component of the scalar-extended algebra. This identification compares
scalar extension of an underlying `K`-module with scalar extension of an `L`-module, and is used
when a construction over `L/K` is transported along `K → E`.

The construction uses Mathlib's `Algebra.TensorProduct.commRight`,
`TensorProduct.AlgebraTensorModule.cancelBaseChange`, and `TensorProduct.comm`.

With `B` acting on the left factor instead, `TensorProduct.cancelBaseChangeLeft` is the
`R`-linear identification `(B ⊗[R] P) ⊗[B] N ≃ P ⊗[R] N` for an `R`-module `P`. Under it,
tensoring a `B`-linear map over `B` with the `B`-module `B ⊗[R] P` becomes tensoring the
underlying `R`-linear map with `P` (`TensorProduct.cancelBaseChangeLeft_lTensor`), so the two are
injective together (`LinearMap.injective_lTensor_iff_injective_lTensor_restrictScalars`). When
`P` is an `R`-algebra, the first is extension of scalars along `B → B ⊗[R] P`; for `P = κ(p)`,
this compares base change to the fibre ring `B ⊗[R] κ(p)` with base change to `κ(p)`.

* `Module.Basis.range_mk_one_eq_span`: the unit pure tensors are the span over the original
  semiring of a base-changed basis.
* `TensorProduct.unitTmulEquiv`: a flat module is equivalent to its unit-tensor image
  under a faithful scalar extension.
* `TensorProduct.free_range_mk_one`: the unit-tensor image of a free module is free.
* `TensorProduct.cancelBaseChangeRight` and `TensorProduct.cancelBaseChangeLeft`: cancelling
  a scalar-extended algebra identifies two iterated scalar extensions.
* `TensorProduct.exists_rTensor_section`, `TensorProduct.exists_smul_linearMap_eq_self`: after
  tensoring over `R` with a division ring `Q` that is an `R`-algebra, a surjection has an
  `R`-linear section, and after tensoring with any `R`-algebra `Q`, multiplication by an element
  whose image in `Q` is a unit has an `R`-linear right inverse.
* `TensorProduct.AlgebraTensorModule.cancelBaseChangeTensor`: tensoring with two
  scalar-extended modules cancels both copies of the extended coefficient ring.
* `TensorProduct.congrIntModule`: `A`-linear equivalence between tensor products `A ⊗[ℤ] M`
  built from any two `ℤ`-module structures on a commutative ring `A`.
* `LinearEquiv.baseChangeₛₗ`: a `σ`-semilinear equivalence `M ≃ M'` and a ring isomorphism
  `τ : A → B` restricting to `σ` give the `τ`-semilinear equivalence `A ⊗[R] M ≃ B ⊗[S] M'`.
-/

public section

open scoped TensorProduct

namespace TauCeti

variable (K L E V : Type*) [CommSemiring K] [CommSemiring L] [CommSemiring E]
  [Algebra K L] [Algebra K E] [AddCommMonoid V] [Module L V] [Module K V]
  [IsScalarTower K L V]

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Cancelling the scalar-extended algebra identifies extension of an `L`-module with extension
of its underlying `K`-module. The map sends `(e ⊗ l) ⊗ v` to `e ⊗ (l • v)`. -/
def _root_.TensorProduct.cancelBaseChangeRight :
    ((E ⊗[K] L) ⊗[L] V) ≃ₗ[E] E ⊗[K] V := by
  let f := (TensorProduct.comm L (E ⊗[K] L) V).restrictScalars K
    ≪≫ₗ (TensorProduct.congr (LinearEquiv.refl L V)
      (Algebra.TensorProduct.commRight K L E).symm.toLinearEquiv).restrictScalars K
    ≪≫ₗ (TensorProduct.AlgebraTensorModule.cancelBaseChange K L L V E).restrictScalars K
    ≪≫ₗ TensorProduct.comm K V E
  refine { f.toAddEquiv with map_smul' := ?_ }
  intro c x
  -- Normalize the additive equivalence's `toFun` field before tensor induction.
  change f (c • x) = c • f x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp [smul_add, hx, hy]
  | tmul a v =>
    induction a using TensorProduct.inductionOn with
    | add a b ha hb => simp [TensorProduct.add_tmul, smul_add, ha, hb]
    | tmul e l => simp [f, TensorProduct.smul_tmul']

end TauCeti

namespace TensorProduct

variable (R B P : Type*) [CommSemiring R] [CommSemiring B] [Algebra R B]
  [AddCommMonoid P] [Module R P]

variable {N N' : Type*} [AddCommMonoid N] [Module R N] [Module B N] [IsScalarTower R B N]
  [AddCommMonoid N'] [Module R N'] [Module B N'] [IsScalarTower R B N']

variable {R B P}

namespace AlgebraTensorModule

section CancelBaseChangeTensor

variable {Q : Type*} [AddCommMonoid Q] [Module R Q]

end CancelBaseChangeTensor

end AlgebraTensorModule

end TensorProduct

namespace LinearMap

open TensorProduct

variable {R B : Type*} [CommSemiring R] [CommSemiring B] [Algebra R B] (P : Type*)
  [AddCommMonoid P] [Module R P] {N N' : Type*} [AddCommMonoid N] [Module R N] [Module B N]
  [IsScalarTower R B N] [AddCommMonoid N'] [Module R N'] [Module B N'] [IsScalarTower R B N']

end LinearMap

namespace TensorProduct

open Module

universe u v w

variable {R : Type u} {K : Type v} {M : Type w}

section CommSemiring

variable [CommSemiring R] [Semiring K] [Algebra R K]
variable [AddCommMonoid M] [Module R M]

/-- The unit pure tensors are the `R`-span of the base change of any basis. -/
theorem _root_.Module.Basis.range_mk_one_eq_span {ι : Type*} (b : Basis ι R M) :
    LinearMap.range (mk R K M 1) =
      Submodule.span R (Set.range (b.baseChange K)) := by
  rw [LinearMap.range_eq_map, ← b.span_eq, Submodule.map_span, ← Set.range_comp]
  exact congrArg (Submodule.span R)
    (congrArg Set.range (funext fun i ↦ (Basis.baseChange_apply K b i).symm))

variable [FaithfulSMul R K]

section Flat

variable [Module.Flat R M]

variable (R K M) in
/-- A flat module is canonically isomorphic to the module of unit pure tensors in its scalar
extension along a faithful algebra. -/
noncomputable def unitTmulEquiv : M ≃ₗ[R] LinearMap.range (mk R K M 1) :=
  LinearEquiv.ofInjective _ (Module.Flat.tensorProduct_mk_injective R M K)

/-- The unit-tensor equivalence sends a vector to its unit pure tensor. This equation
characterizes the equivalence. -/
@[simp]
theorem coe_unitTmulEquiv_apply (m : M) :
    (unitTmulEquiv R K M m : K ⊗[R] M) = 1 ⊗ₜ[R] m := by
  rw [unitTmulEquiv, LinearEquiv.ofInjective_apply, mk_apply]

end Flat

end CommSemiring

end TensorProduct

namespace TensorProduct

section FieldSections

variable {R : Type*} [CommSemiring R] (Q : Type*) [DivisionRing Q] [Algebra R Q]

end FieldSections

section Invertible

variable {R : Type*} [CommSemiring R] (Q : Type*) [Semiring Q] [Algebra R Q]

end Invertible

section IntModule

end IntModule

end TensorProduct

namespace LinearEquiv

open TensorProduct

variable {R S A B M M' : Type*} [CommSemiring R] [CommSemiring S] [Semiring A] [Semiring B]
  [Algebra R A] [Algebra S B]
  {σ : R →+* S} {σ' : S →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
  {τ : A →+* B} {τ' : B →+* A} [RingHomInvPair τ τ'] [RingHomInvPair τ' τ]
  [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module S M']

variable (f : M ≃ₛₗ[σ] M') (h : ∀ r, τ (algebraMap R A r) = algebraMap S B (σ r))

end LinearEquiv
