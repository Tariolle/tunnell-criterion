/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.TensorProduct
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.Representation
import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.RingTheory.Flat.Basic
import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Backport.Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.RingTheory.TensorProduct.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic


/-!
This file supplies the functorial API for extending quadratic spaces along a commutative algebra.
The pure-tensor map also restricts to the polar kernel of a vector, so orthogonal parameters can
be extended before passing to quotient spaces.
It lifts isometries and isometric equivalences by extending their underlying linear maps, records
the interaction with the additive operations on forms, compares direct and successive extension
through a scalar tower, and proves that, over a ring in which `2` is invertible, nondegenerate
forms remain nondegenerate under any free scalar extension (in particular over a field extension in
characteristic not two), with no finiteness assumption. It also
identifies the base change of a diagonal form with the diagonal form obtained by mapping its
coefficients into the target algebra, extends orthogonal and special orthogonal automorphisms so a
quadratic space's rational symmetries act on each scalar extension, and shows that extending scalars
carries the reflection in a vector `v` to the reflection in `1 ⊗ₜ v`, so that a reflection
factorization `τ_{v₀} ⋯ τ_{vₙ₋₁}` extends to the factorization `τ_{1 ⊗ v₀} ⋯ τ_{1 ⊗ vₙ₋₁}`. Base
change also distributes over orthogonal sums, so an isometric equivalence with an orthogonal sum
extends to one between the base changes.

These results complement Mathlib's construction `QuadraticForm.baseChange` and its pure-tensor
evaluation theorem.  They allow localizations of a quadratic space to inherit maps, injective
representations, isotropy, and regularity from the original space without choosing bases in each
completion.
-/

public section
noncomputable section

open scoped TensorProduct

universe uR uA uM uN uP

section CommSemiring

end CommSemiring

section CommRing

variable {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] [Algebra R A]
variable [Invertible (2 : R)]
variable {M : Type uM} {N : Type uN} {P : Type uP}
variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
variable [AddCommGroup P] [Module R P]

variable {Q₁ : QuadraticForm R M} {Q₂ : QuadraticForm R N}
variable {Q₃ : QuadraticForm R P}

/-- Base change of an isometry of quadratic forms.

Unlike `QuadraticMap.Isometry.tmul`, this construction is heterobasic: the original forms are
over `R`, while their base changes are over the possibly different algebra `A`. -/
def QuadraticMap.Isometry.baseChange (f : Q₁ →qᵢ Q₂) (A : Type uA)
    [CommRing A] [Algebra R A] :
    Q₁.baseChange A →qᵢ Q₂.baseChange A where
  toLinearMap := f.toLinearMap.baseChange A
  map_app' x := by
    have h : (Q₂.baseChange A).comp (f.toLinearMap.baseChange A) = Q₁.baseChange A := by
      apply _root_.baseChange_ext
      intro m
      simp
    exact DFunLike.congr_fun h x

/-- On pure tensors, base change of an isometry applies the original isometry to the vector. -/
@[simp]
theorem QuadraticMap.Isometry.baseChange_tmul (f : Q₁ →qᵢ Q₂) (a : A) (m : M) :
    QuadraticMap.Isometry.baseChange f A (a ⊗ₜ m) = a ⊗ₜ f m :=
  LinearMap.baseChange_tmul f.toLinearMap a m

/-- The linear map underlying a base-changed isometry is the base change of the original linear
map. -/
@[simp]
theorem QuadraticMap.Isometry.baseChange_toLinearMap (f : Q₁ →qᵢ Q₂) :
    (QuadraticMap.Isometry.baseChange f A).toLinearMap = f.toLinearMap.baseChange A := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro a m
  simp

/-- Base change of an isometric equivalence of quadratic forms. -/
def QuadraticMap.IsometryEquiv.baseChange (f : Q₁.IsometryEquiv Q₂) (A : Type uA)
    [CommRing A] [Algebra R A] : (Q₁.baseChange A).IsometryEquiv (Q₂.baseChange A) where
  toLinearEquiv := f.toLinearEquiv.baseChange R A
  map_app' x := (QuadraticMap.Isometry.baseChange f.toIsometry A).map_app x

/-- Isometric quadratic forms remain isometric after base change. -/
theorem QuadraticMap.Equivalent.baseChange (h : Q₁.Equivalent Q₂) (A : Type uA)
    [CommRing A] [Algebra R A] : (Q₁.baseChange A).Equivalent (Q₂.baseChange A) :=
  h.elim fun f ↦ ⟨QuadraticMap.IsometryEquiv.baseChange f A⟩

/-- A scalar represented by a quadratic form remains represented after base change. -/
theorem QuadraticMap.Represents.baseChange {Q : QuadraticForm R M} {a : R}
    (h : QuadraticMap.Represents Q a) :
    QuadraticMap.Represents (Q.baseChange A) (algebraMap R A a) := by
  rw [QuadraticMap.represents_iff] at h ⊢
  obtain ⟨v, hv⟩ := h
  exact ⟨1 ⊗ₜ v, by simp [hv, Algebra.smul_def]⟩

namespace QuadraticForm

/-- Extending scalars evaluates a quadratic form at `1 ⊗ₜ v` by applying the algebra map to
its value at `v`. -/
theorem baseChange_one_tmul (Q : QuadraticForm R M) (v : M) :
    Q.baseChange A (1 ⊗ₜ v) = algebraMap R A (Q v) := by
  rw [baseChange_tmul, mul_one, Algebra.smul_def, mul_one]

/-- Polarization after base change, evaluated on pure tensors. -/
@[simp]
theorem polar_baseChange_tmul (Q : QuadraticForm R M) (a b : A) (x y : M) :
    QuadraticMap.polar (Q.baseChange A) (a ⊗ₜ x) (b ⊗ₜ y) =
      (QuadraticMap.polar Q x y) • (a * b) := by
  let : Invertible (2 : A) := (Invertible.map (algebraMap R A) 2).copy 2
    (map_ofNat _ _).symm
  rw [← QuadraticMap.polarBilin_apply_apply, polarBilin_baseChange,
    LinearMap.BilinForm.baseChange_tmul, QuadraticMap.polarBilin_apply_apply]

section Diagonal

variable {ι : Type*} [Fintype ι]

/-- The canonical coordinate equivalence identifies the base change of a diagonal quadratic form
with the diagonal form obtained by mapping each coefficient into the target algebra. -/
def baseChangeWeightedSumSquares (w : ι → R) :
    (QuadraticForm.baseChange A
      (QuadraticMap.weightedSumSquares R w)).IsometryEquiv
      (QuadraticMap.weightedSumSquares A fun i => algebraMap R A (w i)) := by
  classical
  refine
    { toLinearEquiv := TensorProduct.piScalarRight R A A ι
      map_app' := fun x => ?_ }
  have h :
      (QuadraticMap.weightedSumSquares A fun i => algebraMap R A (w i)).comp
          (TensorProduct.piScalarRight R A A ι).toLinearMap =
        QuadraticForm.baseChange A (QuadraticMap.weightedSumSquares R w) := by
    apply baseChange_ext
    intro x
    simp only [QuadraticMap.comp_apply, LinearEquiv.coe_coe,
      TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul,
      baseChange_tmul, mul_one]
    simp [QuadraticMap.weightedSumSquares_apply, Algebra.smul_def]
  exact DFunLike.congr_fun h x

end Diagonal

/-- The canonical equivalence distributing tensor product over a product identifies the base
change of an orthogonal sum with the orthogonal sum of the base changes. -/
def baseChangeProd (Q : QuadraticForm R M) (Q' : QuadraticForm R N) :
    (QuadraticForm.baseChange A (Q.prod Q')).IsometryEquiv
      ((Q.baseChange A).prod (Q'.baseChange A)) where
  toLinearEquiv := TensorProduct.prodRight R A A M N
  map_app' x := by
    have h : ((Q.baseChange A).prod (Q'.baseChange A)).comp
        (TensorProduct.prodRight R A A M N).toLinearMap =
          QuadraticForm.baseChange A (Q.prod Q') := by
      apply baseChange_ext
      intro m
      simp [Algebra.smul_def]
    exact DFunLike.congr_fun h x

end QuadraticForm

namespace QuadraticForm

/-- Base change sends the zero quadratic form to the zero quadratic form. -/
@[simp]
theorem baseChange_zero : (0 : QuadraticForm R M).baseChange A = 0 := by
  apply baseChange_ext
  simp

/-- Scaling before base change agrees with scaling by the image of the scalar afterward. -/
@[simp]
theorem baseChange_smul (r : R) (Q : QuadraticForm R M) :
    (r • Q).baseChange A = algebraMap R A r • Q.baseChange A := by
  apply baseChange_ext
  simp [Algebra.smul_def, mul_comm]

/-- Isotropy is preserved by a faithful scalar extension when the underlying module is flat. -/
theorem not_anisotropic_baseChange [FaithfulSMul R A] [Module.Flat R M]
    {Q : QuadraticForm R M} (hQ : ¬ Q.Anisotropic) :
    ¬ (Q.baseChange A).Anisotropic := by
  rw [QuadraticMap.not_anisotropic_iff_exists] at hQ ⊢
  obtain ⟨x, hx, hQx⟩ := hQ
  refine ⟨1 ⊗ₜ x, ?_, by simp [hQx]⟩
  intro hzero
  apply hx
  apply Module.Flat.tensorProduct_mk_injective R M A
  simpa using hzero

/-- Over a ring in which `2` is invertible, a nondegenerate quadratic form stays nondegenerate
after any free scalar extension, with no finiteness assumption on the module; in particular after
any extension of a base field of characteristic not two. -/
theorem Nondegenerate.baseChange [Module.Free R A] {Q : QuadraticForm R M}
    (hQ : Q.Nondegenerate) : (Q.baseChange A).Nondegenerate := by
  let : Invertible (2 : A) :=
    (Invertible.map (algebraMap R A) 2).copy 2 (map_ofNat _ _).symm
  rw [← QuadraticMap.nondegenerate_associated_iff, associated_baseChange]
  exact LinearMap.BilinForm.Nondegenerate.baseChange A
    (QuadraticMap.nondegenerate_associated_iff.mpr hQ)

end QuadraticForm

/-- Representation of one quadratic form by another is preserved by flat base change. -/
theorem QuadraticMap.IsRepresentedBy.baseChange [Module.Flat R A]
    {Q : QuadraticForm R M} {Q' : QuadraticForm R N}
    (h : Q.IsRepresentedBy Q') :
    (Q.baseChange A).IsRepresentedBy (Q'.baseChange A) := by
  rw [QuadraticMap.isRepresentedBy_iff] at h ⊢
  obtain ⟨f, hf, hQ⟩ := h
  let g : Q →qᵢ Q' := ⟨f, hQ⟩
  refine ⟨(g.baseChange A).toLinearMap, ?_, g.baseChange A |>.map_app⟩
  have hinjective : Function.Injective (f.lTensor A) :=
    Module.Flat.lTensor_preserves_injective_linearMap f hf
  intro x y hxy
  apply hinjective
  simpa only [QuadraticMap.Isometry.baseChange_toLinearMap,
    LinearMap.baseChange_eq_ltensor] using hxy

section OrthogonalGroup

open TauCeti.QuadraticMap

/-! ### Orthogonal groups -/

/-- If `Q v` is invertible, then so is the value `algebraMap R A (Q v)` of `Q.baseChange A` at
`1 ⊗ₜ v`. -/
instance TauCeti.QuadraticMap.invertibleBaseChangeOneTmul (Q : QuadraticForm R M) (v : M)
    [Invertible (Q v)] :
    Invertible (Q.baseChange A (1 ⊗ₜ v)) :=
  (Invertible.map (algebraMap R A) (Q v)).copy _ (by
    rw [Q.baseChange_one_tmul])

end OrthogonalGroup

end CommRing

section ScalarTower

variable {R : Type uR} {A : Type uA} {B : Type uN}
variable [CommRing R] [CommRing A] [CommRing B]
variable [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B]
variable [Invertible (2 : R)]
variable {M : Type uM} [AddCommGroup M] [Module R M]

namespace QuadraticForm

/-- Direct base change through a scalar tower is isometric to successive base change.

The underlying linear equivalence is the inverse of Mathlib's canonical cancellation
`B ⊗[A] (A ⊗[R] M) ≃ B ⊗[R] M`. -/
def baseChangeBaseChange (Q : QuadraticForm R M) :
    letI : Invertible (2 : A) :=
      (Invertible.map (algebraMap R A) 2).copy 2 (map_ofNat _ _).symm
    (Q.baseChange B).IsometryEquiv ((Q.baseChange A).baseChange B) :=
  letI : Invertible (2 : A) :=
    (Invertible.map (algebraMap R A) 2).copy 2 (map_ofNat _ _).symm
  { toLinearEquiv :=
      (TensorProduct.AlgebraTensorModule.cancelBaseChange R A B B M).symm
    map_app' x := by
      have h : ((Q.baseChange A).baseChange B).comp
          (TensorProduct.AlgebraTensorModule.cancelBaseChange R A B B M).symm.toLinearMap =
          Q.baseChange B := by
        apply baseChange_ext
        intro m
        simp only [QuadraticMap.comp_apply, LinearEquiv.coe_coe,
          TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
          baseChange_tmul, mul_one, smul_assoc, one_smul]
      exact DFunLike.congr_fun h x }

end QuadraticForm

section OrthogonalGroup

open TauCeti.QuadraticMap

end OrthogonalGroup

end ScalarTower

section Field

variable {K : Type uR} {L : Type uA} [Field K] [Field L] [Algebra K L]
variable {V : Type uM} [AddCommGroup V] [Module K V]

namespace QuadraticForm

end QuadraticForm

end Field

section PolarKernel

open QuadraticMap TauCeti.QuadraticMap

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Invertible (2 : R)]

end PolarKernel
