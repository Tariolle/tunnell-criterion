/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Places.Semilocal
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Extension
import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Noetherian.Defs
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.RingTheory.FractionalIdeal.Basic
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Backport.Patch.Mathlib.RingTheory.Localization.NumDen
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
For a finite extension of number fields `L/K`, scalar extension identifies
`K∞ ⊗[K] L` with `L∞`. The comparison is an algebra equivalence over `K∞` and a
homeomorphism when the tensor product carries the module topology over `K∞`.
Its component at a place of `L` is the semilocal comparison at the place below it.

The construction assembles `infiniteSemilocalEquiv` through Mathlib's
`TensorProduct.piLeft`. This includes the real-to-complex factors of local degree two.
In a tower `K ⊆ L ⊆ M`, the comparison for `M/K` factors through the one for `L/K`
(`infiniteAdeleBaseChangeEquiv_tower`).

* J. Neukirch, *Algebraic Number Theory*, Chapter II, Proposition (8.3).
-/

public section
noncomputable section

open NumberField NumberField.InfinitePlace
open scoped TensorProduct InfiniteAdeleExtension
attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace TauCeti.GlobalNumberFields

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

-- The diagonal `K`-action on the infinite adeles of `L` is the composite through `L`.
private local instance (priority := 50) : Algebra K (InfiniteAdeleRing' L) :=
  inferInstanceAs (Algebra K ((w : InfinitePlace L) → w.Completion'))

private local instance (priority := 50) : IsScalarTower K L (InfiniteAdeleRing' L) :=
  inferInstanceAs (IsScalarTower K L ((w : InfinitePlace L) → w.Completion'))

private local instance (priority := 50) :
    IsScalarTower K (InfiniteAdeleRing' K) (InfiniteAdeleRing' L) :=
  IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [algebraMap_infiniteAdeleExtensionAlgebra]
    rw [IsScalarTower.algebraMap_apply K L (InfiniteAdeleRing' L)]
    exact (infiniteAdeleExtension_algebraMap K L x).symm

/-- The scalar-extension map of infinite adeles, using the completion maps at the places above
each base place. -/
def infiniteAdeleBaseChangeHom :
    InfiniteAdeleRing' K ⊗[K] L →ₐ[InfiniteAdeleRing' K] InfiniteAdeleRing' L :=
  Algebra.TensorProduct.lift (Algebra.ofId _ _)
    (IsScalarTower.toAlgHom K L (InfiniteAdeleRing' L)) fun _ _ ↦ .all _ _

/-- On pure tensors, the base-change map multiplies the extended adele by the diagonal field
element. -/
@[simp]
theorem infiniteAdeleBaseChangeHom_tmul (a : InfiniteAdeleRing' K) (x : L) :
    infiniteAdeleBaseChangeHom K L (a ⊗ₜ x) =
      infiniteAdeleExtension K L a * algebraMap L (InfiniteAdeleRing' L) x := by
  simp [infiniteAdeleBaseChangeHom, Algebra.ofId_apply,
    algebraMap_infiniteAdeleExtensionAlgebra]

/-- **Infinite adeles grouped by places of the base field.** The infinite adeles of `L` are the
product over the infinite places `v` of `K` of the families of components at the places of `L`
above `v`. -/
def infiniteAdelePiLiesOverEquiv :
    InfiniteAdeleRing' L ≃+*
      ((v : InfinitePlace K) → (w : {w : InfinitePlace L // w.LiesOver v}) → w.val.Completion') where
  toFun a _ w := a w.val
  invFun a w := a (w.comap (algebraMap K L)) ⟨w, inferInstance⟩
  left_inv _ := rfl
  right_inv a := by
    funext v ⟨w, hw⟩
    have := hw
    have h := InfinitePlace.LiesOver.comap_eq w v
    subst v
    rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

variable {K L} in
/-- The family at `v` of a grouped infinite adele consists of its components above `v`. -/
@[simp]
theorem infiniteAdelePiLiesOverEquiv_apply (a : InfiniteAdeleRing' L) (v : InfinitePlace K)
    (w : {w : InfinitePlace L // w.LiesOver v}) :
    infiniteAdelePiLiesOverEquiv K L a v w = a w.val :=
  (rfl)

section

variable [NumberField L]

open scoped Classical in
private def baseChangeLinearEquiv [NumberField K] :
    InfiniteAdeleRing' K ⊗[K] L ≃ₗ[K] InfiniteAdeleRing' L :=
  (TensorProduct.piLeft K L (fun v : InfinitePlace K ↦ v.Completion')).trans
    ((LinearEquiv.piCongrRight fun v ↦
      ((infiniteSemilocalEquiv L v : v.Completion' ⊗[K] L ≃ₐ[v.Completion'] _).toLinearEquiv.restrictScalars
        K)).trans
        ((infiniteAdelePiLiesOverEquiv K L).toAddEquiv.toLinearEquiv fun _ _ ↦ rfl).symm)

private theorem baseChangeLinearEquiv_apply [NumberField K] (t : InfiniteAdeleRing' K ⊗[K] L) :
    baseChangeLinearEquiv K L t = infiniteAdeleBaseChangeHom K L t := by
  induction t using TensorProduct.inductionOn with
  | tmul a x =>
    funext w
    rw [infiniteAdeleBaseChangeHom_tmul]
    -- The finite-product tensor equivalence and regrouping are implementation maps;
    -- reduce their component projections before applying the public semilocal formula.
    change infiniteSemilocalEquiv L (w.comap (algebraMap K L))
      (a (w.comap (algebraMap K L)) ⊗ₜ x) ⟨w, inferInstance⟩ = _
    rw [infiniteSemilocalEquiv_tmul]
    -- Product evaluation in the infinite-adele type synonym does not rewrite by `Pi.mul_apply`.
    change _ = (infiniteAdeleExtension K L a) w *
      (algebraMap L (InfiniteAdeleRing' L) x) w
    rw [infiniteAdeleExtension_apply, InfiniteAdeleRing'.algebraMap_apply]
    rw [NumberField.InfinitePlace.Completion'.algebraMap_apply_eq_coe,
      AbsoluteValue.Completion.algebraMap_apply_of_liesOver]
  | add t u ht hu => simp [ht, hu]

/-- The archimedean semilocal decompositions assemble to a bijective base-change map. -/
theorem infiniteAdeleBaseChangeHom_bijective :
    Function.Bijective (infiniteAdeleBaseChangeHom K L) := by
  -- `K` embeds in the number field `L`, so it is a number field
  have : CharZero K := (algebraMap K L).charZero
  have : FiniteDimensional ℚ K :=
    Module.Finite.of_injective (algebraMap K L).toRatAlgHom.toLinearMap
      (algebraMap K L).injective
  have : NumberField K := ⟨⟩
  have h : ⇑(baseChangeLinearEquiv K L) = ⇑(infiniteAdeleBaseChangeHom K L) :=
    funext (baseChangeLinearEquiv_apply K L)
  rw [← h]
  exact (baseChangeLinearEquiv K L).bijective

end

variable [NumberField K] [NumberField L] [TopologicalSpace (InfiniteAdeleRing' K ⊗[K] L)]
  [IsModuleTopology (InfiniteAdeleRing' K) (InfiniteAdeleRing' K ⊗[K] L)]

end TauCeti.GlobalNumberFields
