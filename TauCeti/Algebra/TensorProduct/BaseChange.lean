/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- Public: `Mathlib.RingTheory.TensorProduct.Basic` carries the `L`-algebra structure
-- `Algebra.TensorProduct.leftAlgebra` on `L ⊗[K] A`, which occurs in both types below.
-- `Mathlib.LinearAlgebra.TensorProduct.Opposite` carries the algebra structures on `Aᵐᵒᵖ` and
-- `(L ⊗[K] A)ᵐᵒᵖ` in the type of `baseChangeOpAlgEquiv`, and the compiler needs
-- `Algebra.TensorProduct.opAlgEquiv`, used in its body, to be public.
-- `Tower` supplies the underlying linear scalar-extension equivalences.
-- Public: `Algebra.TensorProduct.congr` supplies the scalar-automorphism action exported below,
-- and `TensorProduct.map` occurs in the type of `ScalarAut.comul_smul` downstream.

public import Mathlib.Algebra.Ring.Action.End
public import Mathlib.LinearAlgebra.TensorProduct.Opposite
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.TensorProduct.Maps
public import Backport.Patch.Mathlib.Algebra.Star.Module
public import Backport.Patch.Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.TensorProduct.Tower


/-!
Scalar extension along a commutative `K`-algebra `L` distributes over the tensor product, commutes
with passing to the opposite algebra, and composes in stages:

* `LinearMap.lid_rTensor_distribBaseChange_symm`: pairing against a linear functional commutes with
  distributing scalar extension over a tensor product.
* `AlgHom.liftEquiv_toLinearMap`: the algebra map out of a scalar extension attached to `f` is
  the scalar extension `LinearMap.liftBaseChange` of `f`, as a linear map.
* `AlgHom.toLinearMap_tensorProduct_map_id`, `AlgHom.coe_tensorProduct_map_id`:
  `Algebra.TensorProduct.map (AlgHom.id S R') f` agrees, as an `S`-linear map (and as a function),
  with `f.toLinearMap.baseChange R'`, for any intermediate commutative semiring `S` between `R`
  and `R'`.
* `Subalgebra.coe_lTensor_val_eq_lTensor_subtype`: scalar extension of a subalgebra inclusion
  acts as the tensor of its submodule inclusion.
* `TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv`:
  `L ⊗[K] (A ⊗[K] B) ≃ₐ[L] (L ⊗[K] A) ⊗[L] (L ⊗[K] B)`;
* `TauCeti.Algebra.mulBaseChange`: the map
  `(L ⊗[K] A) ⊗[K] (L ⊗[K] B) →ₐ[L] L ⊗[K] (A ⊗[K] B)` multiplying the scalar factors;
* `TauCeti.Algebra.TensorProduct.baseChangeOpAlgEquiv`: `L ⊗[K] Aᵐᵒᵖ ≃ₐ[L] (L ⊗[K] A)ᵐᵒᵖ`;
* `TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv`:
  `M ⊗[L] (L ⊗[K] A) ≃ₐ[M] M ⊗[K] A` for a tower `K → L → M`.
* `TauCeti.Algebra.TensorProduct.baseChangeTowerRightAlgEquiv`: the same tower comparison as an
  `M`-algebra equivalence with tensor factors in coordinate-ring order,
  `(L ⊗[K] A) ⊗[L] M ≃ₐ[M] A ⊗[K] M`.
* `Algebra.TensorProduct.rightMulSemiringAction`: a monoid acting on `L` by
  `K`-algebra endomorphisms acts on `A ⊗[K] L` through the right factor.
* `TauCeti.Algebra.TensorProduct.baseChangeAutHom`: the base change `σ ↦ id ⊗ σ` of
  automorphisms of `L` along a commutative algebra `A`, acting on `A ⊗[K] L`; it is
  `MulSemiringAction.toAlgAut` of the right-factor action
  (`rightMulSemiringAction_smul_eq_baseChangeAutHom`).
* `TauCeti.ScalarAut.semilinearMap`: the scalar action as a semilinear map over `L`.
* `TauCeti.ScalarAut.tensorProductMap_eq_smul`, `TauCeti.ScalarAut.algebraTensorProductMap_eq_smul`:
  the scalar-factor action of `σ` is both `TensorProduct.map σ id` and
  `Algebra.TensorProduct.map σ id`.
* `TauCeti.ScalarAut.map_smul_eq_of_forall_one_tmul`: an `L`-linear map out of `L ⊗[K] A`
  intertwines the action of `σ` with a `σ`-semilinear map fixing the images of the tensors `1 ⊗ a`.
* `TauCeti.ScalarAut.toAlgAut` and `TauCeti.ScalarAut.instMulSemiringAction`: scalar
  automorphisms act on a scalar extension through its scalar factor, by algebra automorphisms.
* `TauCeti.ScalarAut.toAlgAut_apply`: this algebra automorphism is the linear map `σ ⊗ id`.
* `TauCeti.ScalarAut.baseChangeMap_smul`: scalar extension of an algebra map is equivariant for
  scalar automorphisms.
* `TauCeti.Algebra.TensorProduct.baseChangeSemilinearAction`: the semilinear ring-automorphism
  action `γ • (b ⊗ d) = (γ • b) ⊗ d` of a group acting on `B` by `A`-algebra automorphisms,
  agreeing pointwise with `TensorProduct.leftHasSMul`
  (`TensorProduct.baseChangeSemilinearAction_eq_smul`).

All four equivalences are opaque: their bodies are not `@[expose]`d. The `_tmul` and
`_symm_tmul` simp lemmas describe their action in both directions. For tensor-product base change,
`TauCeti.Algebra.TensorProduct.baseChangeTensorAlgEquiv_toLinearEquiv` identifies the underlying
Mathlib linear equivalence. Equalities of algebra-map composites record compatibility with
the second-factor inclusion, with fourfold tensor interchange and with scalar extension in stages.

Mathlib's `Algebra.TensorProduct.cancelBaseChange` supplies the tower comparison for a commutative
algebra being extended. The tower comparisons here also support noncommutative algebras, including
central simple algebras.

These are statements about scalar extension as such, with no central-simplicity hypotheses. They
supply the compatibility isomorphisms needed to extend central simple algebras, Brauer classes,
and coordinate rings along base field extensions.

P. Gille, T. Szamuely, *Central Simple Algebras and Galois Cohomology*, Section 2.2.
-/

public section

namespace TauCeti

open scoped TensorProduct

universe u v w x

namespace Algebra.TensorProduct

variable (K L A B : Type*) [CommSemiring K] [CommSemiring L] [Algebra K L]
  [Semiring A] [Algebra K A] [Semiring B] [Algebra K B]

/-- **Base change distributes over the tensor product**: extending `A ⊗[K] B` to `L` is the same as
extending each factor and tensoring over `L`.

Neither factor has to be commutative, central, or simple. The underlying linear equivalence is
`TensorProduct.AlgebraTensorModule.distribBaseChange`. -/
def baseChangeTensorAlgEquiv :
    L ⊗[K] (A ⊗[K] B) ≃ₐ[L] (L ⊗[K] A) ⊗[L] (L ⊗[K] B) :=
  Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct
    (_root_.TensorProduct.AlgebraTensorModule.distribBaseChange K L A B)
    (fun l₁ l₂ z₁ z₂ => by
      induction z₁ using TensorProduct.inductionOn with
      | add x y hx hy => simp [TensorProduct.tmul_add, add_mul, hx, hy]
      | tmul a₁ b₁ =>
        induction z₂ using TensorProduct.inductionOn with
        | add x y hx hy => simp [TensorProduct.tmul_add, mul_add, hx, hy]
        | tmul a₂ b₂ => simp [Algebra.TensorProduct.tmul_mul_tmul])
    (by simp [Algebra.TensorProduct.one_def])

end Algebra.TensorProduct

namespace Algebra

open TauCeti.Algebra.TensorProduct

variable (K L A B : Type*) [CommSemiring K] [CommSemiring L] [Algebra K L]
  [Semiring A] [Algebra K A] [Semiring B] [Algebra K B]

end Algebra

namespace Algebra.TensorProduct

variable (K L A B : Type*) [CommSemiring K] [CommSemiring L] [Algebra K L]
  [Semiring A] [Algebra K A] [Semiring B] [Algebra K B]

/-! ### Base change in stages -/

section Tower

variable (M : Type*) [CommSemiring M] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

/-- **Base change composes in stages**: for a tower `K → L → M`, extending `A` first to `L` and
then to `M` is extending it to `M` in one step, `M ⊗[L] (L ⊗[K] A) ≃ₐ[M] M ⊗[K] A`.

The underlying linear equivalence is `TensorProduct.AlgebraTensorModule.cancelBaseChange`.
Unlike `Algebra.TensorProduct.cancelBaseChange`, this allows noncommutative `A`. -/
def baseChangeTowerAlgEquiv : M ⊗[L] (L ⊗[K] A) ≃ₐ[M] M ⊗[K] A :=
  (AlgEquiv.ofLinearEquiv (_root_.TensorProduct.AlgebraTensorModule.cancelBaseChange K L M M A).symm
    (by simp [Algebra.TensorProduct.one_def])
    (LinearMap.map_mul_of_map_mul_tmul fun _ _ _ _ ↦ by simp)).symm

end Tower

section RightTower

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable (K L A M : Type*) [CommSemiring K] [CommSemiring L] [Algebra K L]
  [Semiring A] [Algebra K A] [CommSemiring M] [Algebra K M] [Algebra L M]
  [IsScalarTower K L M]

end RightTower

end Algebra.TensorProduct

namespace ScalarAut

section Module

-- The action of a scalar automorphism on `L ⊗[K] A` is the left-factor action, which is already
-- available as soon as `A` is a `K`-module. `instMulSemiringAction` below records that it is a
-- `MulSemiringAction` when `A` carries an algebra structure; it does not introduce the action.
variable {K L A : Type*} [CommSemiring K] [Semiring L] [Algebra K L]
  [AddCommMonoid A] [Module K A]

end Module

variable {K L A : Type*} [CommSemiring K] [Semiring L] [Algebra K L]
  [Semiring A] [Algebra K A]

-- Exposed so that `instMulSemiringAction` stays definitionally the left-factor action of Mathlib
-- (`smul_tmul`, `smul_def`) in importing modules.

end ScalarAut

namespace Algebra.TensorProduct

section SemilinearAction

variable (A B D Γ : Type*) [CommSemiring A] [Semiring D] [Algebra A D]
  [Group Γ]

end SemilinearAction

end Algebra.TensorProduct

end TauCeti

/-! The right-factor action lives in Mathlib's root `Algebra.TensorProduct` namespace, since its
API is stated about the Mathlib type `A ⊗[K] L`. -/

open scoped TensorProduct

namespace Algebra.TensorProduct

variable {K : Type*} [CommSemiring K] (A L G : Type*) [CommSemiring A] [Algebra K A] [Semiring L]
  [Algebra K L] [Monoid G] [MulSemiringAction G L] [SMulCommClass G K L]

/-- A monoid acting on `L` by `K`-algebra endomorphisms acts on `A ⊗[K] L` through the right
factor, by `A`-algebra endomorphisms: `g • (a ⊗ x) = a ⊗ (g • x)`.

This is not a global instance: when `G` also acts on `A`, Mathlib's action through the left factor
would make the action of `G` on `A ⊗[K] L` ambiguous. -/
noncomputable abbrev rightMulSemiringAction : MulSemiringAction G (A ⊗[K] L) where
  smul g := map (AlgHom.id A A) (MulSemiringAction.toAlgHom K L g)
  one_smul := DFunLike.congr_fun (f := map (AlgHom.id A A)
    (MulSemiringAction.toAlgHom K L (1 : G))) (g := AlgHom.id A _)
    (ext' fun _ _ ↦ by simp)
  mul_smul g h := DFunLike.congr_fun (f := map (AlgHom.id A A)
    (MulSemiringAction.toAlgHom K L (g * h)))
    (g := (map (AlgHom.id A A) (MulSemiringAction.toAlgHom K L g)).comp
      (map (AlgHom.id A A) (MulSemiringAction.toAlgHom K L h)))
    (ext' fun _ _ ↦ by simp [mul_smul])
  smul_zero _ := map_zero _
  smul_add _ := map_add _
  smul_one _ := map_one _
  smul_mul _ := map_mul _

attribute [local instance] rightMulSemiringAction

variable {A L G}

/-- The right-factor action of `g` is the `A`-algebra map `id ⊗ g`. -/
theorem rightMulSemiringAction_smul_def (g : G) (z : A ⊗[K] L) :
    g • z = map (AlgHom.id A A) (MulSemiringAction.toAlgHom K L g) z :=
  rfl

/-- The right-factor action on a pure tensor. -/
@[simp]
theorem rightMulSemiringAction_smul_tmul (g : G) (a : A) (x : L) :
    g • (a ⊗ₜ[K] x) = a ⊗ₜ (g • x) :=
  rfl

/-- The right-factor action is by `A`-linear maps. -/
instance rightMulSemiringAction_smulCommClass : SMulCommClass G A (A ⊗[K] L) where
  smul_comm g a z := by
    simp only [rightMulSemiringAction_smul_def, map_smul]

end Algebra.TensorProduct

namespace TauCeti.Algebra.TensorProduct

section AutHom

variable {K : Type*} [CommSemiring K] (A L : Type*) [CommSemiring A] [Algebra K A] [Semiring L]
  [Algebra K L]

attribute [local instance] _root_.Algebra.TensorProduct.rightMulSemiringAction

/-- The base change `σ ↦ id ⊗ σ` of automorphisms of `L` along a commutative `K`-algebra `A`,
as a homomorphism into the `A`-algebra automorphisms of `A ⊗[K] L`: Mathlib's
`MulSemiringAction.toAlgAut` of the right-factor action
`Algebra.TensorProduct.rightMulSemiringAction`. This is the analogue for automorphism groups of
Mathlib's `Module.End.baseChangeHom`. -/
noncomputable def baseChangeAutHom : (L ≃ₐ[K] L) →* (A ⊗[K] L ≃ₐ[A] A ⊗[K] L) :=
  MulSemiringAction.toAlgAut (L ≃ₐ[K] L) A (A ⊗[K] L)

variable {A L}

/-- The base change of an automorphism on a pure tensor. -/
@[simp]
theorem baseChangeAutHom_tmul (σ : L ≃ₐ[K] L) (a : A) (x : L) :
    baseChangeAutHom A L σ (a ⊗ₜ x) = a ⊗ₜ σ x :=
  (rfl)

end AutHom

end TauCeti.Algebra.TensorProduct
