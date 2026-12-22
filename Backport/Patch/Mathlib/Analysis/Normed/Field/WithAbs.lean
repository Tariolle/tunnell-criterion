/-
Copyright (c) 2024 Salvatore Mercuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Salvatore Mercuri

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.Analysis.Normed.Field.WithAbs
public import Mathlib.Analysis.Normed.Field.Instances
public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.Analysis.Normed.Field.TransferInstance
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.Normed.Ring.WithAbs
public import Mathlib.FieldTheory.Separable
public import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.UniformField
public import Backport.Patch.Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Backport.Patch.Mathlib.Algebra.Polynomial.Basic
public import Backport.Patch.Mathlib.Algebra.Polynomial.Coeff
public import Backport.Patch.Mathlib.Algebra.Polynomial.Degree.Operations
public import Backport.Patch.Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Backport.Patch.Mathlib.Algebra.Ring.GeomSum
public import Backport.Patch.Mathlib.Algebra.Ring.Parity
public import Backport.Patch.Mathlib.Algebra.Squarefree.Basic
public import Backport.Patch.Mathlib.Analysis.Normed.Ring.WithAbs
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.TensorProduct.Tower
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Backport.Patch.Mathlib.RingTheory.Localization.FractionRing
public import Backport.Patch.Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Backport.Patch.Mathlib.Topology.Constructions

/- Declarations of `Mathlib.Analysis.Normed.Field.WithAbs` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/

/- port: Mathlib 31ce06ea made `AbsoluteValue.Completion` a one-field structure around
`UniformSpace.Completion (WithAbs v)`; at d13f23b7 it is an `abbrev` for that completion. This file
provides the 31ce06ea API on top of the d13f23b7 definition (`toCompletion`, `ofCompletion` and
`equiv` are identities). -/

public section

open Topology

namespace AbsoluteValue

open WithAbs

variable {J K L : Type*} [Field J] [Field K] [Field L]
  [Algebra J K] [Algebra J L] [Algebra K L] [IsScalarTower J K L]
  (u : AbsoluteValue J ℝ) (v : AbsoluteValue K ℝ) (w : AbsoluteValue L ℝ)
  [v.LiesOver u] [w.LiesOver u] [w.LiesOver v]

namespace Completion

/-- `Completion.toCompletion` and `Completion.ofCompletion` as an equivalence. -/
noncomputable def equiv : v.Completion ≃+* UniformSpace.Completion (WithAbs v) :=
  RingEquiv.refl _

variable {v}

/-- The ring homomorphism from `v.Completion` to `UniformSpace.Completion (WithAbs v)`. -/
noncomputable def toCompletion : v.Completion →+* UniformSpace.Completion (WithAbs v) :=
  RingHom.id _

/-- The ring homomorphism from `UniformSpace.Completion (WithAbs v)` to `v.Completion`. -/
noncomputable def ofCompletion : UniformSpace.Completion (WithAbs v) →+* v.Completion :=
  RingHom.id _

@[simp]
theorem equiv_apply (x : v.Completion) : equiv v x = x.toCompletion := by
  rfl

@[simp]
theorem equiv_symm_apply (x : UniformSpace.Completion (WithAbs v)) :
    (equiv v).symm x = .ofCompletion x := by
  rfl

@[simp]
theorem toCompletion_ofCompletion (x : UniformSpace.Completion (WithAbs v)) :
    toCompletion (ofCompletion x) = x := by
  rfl

@[simp]
theorem ofCompletion_toCompletion (x : v.Completion) : ofCompletion (toCompletion x) = x := by
  rfl

variable (v)

theorem toCompletion_injective : Function.Injective (toCompletion (v := v)) :=
  (equiv v).injective

theorem ofCompletion_injective : Function.Injective (ofCompletion (v := v)) :=
  (equiv v).symm.injective

theorem toCompletion_surjective : Function.Surjective (toCompletion (v := v)) :=
  (equiv v).surjective

theorem ofCompletion_surjective : Function.Surjective (ofCompletion (v := v)) :=
  (equiv v).symm.surjective

variable {v}

@[simp]
theorem toCompletion_inj {x y : v.Completion} : toCompletion x = toCompletion y ↔ x = y :=
  (toCompletion_injective v).eq_iff

@[simp]
theorem norm_toCompletion (x : v.Completion) : ‖toCompletion x‖ = ‖x‖ := by
  rfl

@[simp]
theorem norm_ofCompletion (x : UniformSpace.Completion (WithAbs v)) :
    ‖(ofCompletion x : v.Completion)‖ = ‖x‖ := by
  rfl

variable (v)

theorem isometry_toCompletion : Isometry (toCompletion (v := v)) :=
  Isometry.of_dist_eq fun _ _ ↦ rfl

theorem isometry_ofCompletion : Isometry (ofCompletion (v := v)) :=
  Isometry.of_dist_eq fun _ _ ↦ rfl

/-- `Completion.toCompletion` as an isometry equivalence onto the underlying completion. -/
noncomputable def isometryEquiv : v.Completion ≃ᵢ UniformSpace.Completion (WithAbs v) where
  toEquiv := (equiv v).toEquiv
  isometry_toFun := isometry_toCompletion v

theorem continuous_toCompletion : Continuous (toCompletion (v := v)) :=
  (isometry_toCompletion v).continuous

theorem continuous_ofCompletion : Continuous (ofCompletion (v := v)) :=
  (isometry_ofCompletion v).continuous

variable {v}

/-- The coercion from `WithAbs v` to `v.Completion` (at d13f23b7, the coercion into the
uniform-space completion). -/
noncomputable abbrev coe (x : WithAbs v) : v.Completion :=
  (x : UniformSpace.Completion (WithAbs v))

@[simp]
theorem toCompletion_coe (x : WithAbs v) :
    toCompletion (x : v.Completion) = (x : UniformSpace.Completion (WithAbs v)) := by
  rfl

theorem ofCompletion_coe (x : WithAbs v) :
    ofCompletion (x : UniformSpace.Completion (WithAbs v)) = (x : v.Completion) := by
  rfl

theorem norm_coe (x : WithAbs v) : ‖(x : v.Completion)‖ = v x.ofAbs :=
  UniformSpace.Completion.norm_coe x

variable (v)

theorem continuous_coe : Continuous ((↑) : WithAbs v → v.Completion) :=
  UniformSpace.Completion.continuous_coe _

theorem denseRange_coe : DenseRange ((↑) : WithAbs v → v.Completion) :=
  UniformSpace.Completion.denseRange_coe

variable {v}

/-- Induction on the completion of a field at an absolute value: a closed property that
holds on the image of `K` holds everywhere. -/
@[elab_as_elim]
theorem induction_on {p : v.Completion → Prop} (x : v.Completion) (hp : IsClosed {x | p x})
    (ih : ∀ a : WithAbs v, p a) : p x :=
  UniformSpace.Completion.induction_on (p := p) x hp ih

/-- Two continuous functions out of `v.Completion` into a Hausdorff space that agree on `K`
are equal. -/
theorem ext {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f g : v.Completion → Y}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ a : WithAbs v, f a = g a) : f = g :=
  (denseRange_coe v).equalizer hf hg (funext h)

variable (v)

section Algebra

variable {R : Type*} [CommSemiring R] [Algebra R (WithAbs v)]
  [UniformContinuousConstSMul R (WithAbs v)]

theorem algebraMap_def (r : R) :
    algebraMap R v.Completion r = (algebraMap R (WithAbs v) r : v.Completion) := by
  rfl

end Algebra

section LiesOver

/-- If `w` lies over `v`, then the ring homomorphism `v.Completion →+* w.Completion` induced by
`algebraMap K L`. -/
noncomputable def map : v.Completion →+* w.Completion :=
  UniformSpace.Completion.mapRingHom (WithAbs.map v w (algebraMap K L))
    (WithAbs.isometry_map v w).continuous

theorem isometry_map : Isometry (map v w) :=
  UniformSpace.Completion.isometry_mapRingHom (WithAbs.isometry_map v w)

theorem continuous_map : Continuous (map v w) := (isometry_map v w).continuous

@[simp]
theorem map_coe (x : WithAbs v) : map v w (x : v.Completion) = WithAbs.map v w (algebraMap K L) x :=
  UniformSpace.Completion.mapRingHom_coe (WithAbs.isometry_map v w).continuous x

@[simp]
theorem map_comp_map : (map v w).comp (map u v) = map u w :=
  DFunLike.ext' <| ext ((continuous_map v w).comp (continuous_map u v)) (continuous_map u w)
    (by simp [IsScalarTower.algebraMap_apply J K L])

@[simp]
theorem map_map (x : u.Completion) : map v w (map u v x) = map u w x :=
  congr($(map_comp_map u v w) x)

variable
  [Algebra u.Completion v.Completion] [IsScalarTower J u.Completion v.Completion]
  [Algebra u.Completion w.Completion] [IsScalarTower J u.Completion w.Completion]
  [Algebra v.Completion w.Completion] [IsScalarTower K v.Completion w.Completion]
  [ContinuousSMul u.Completion v.Completion]
  [ContinuousSMul u.Completion w.Completion]
  [ContinuousSMul v.Completion w.Completion]

theorem algebraMap_eq_of_liesOver : algebraMap v.Completion w.Completion = map v w :=
  algebraMap_eq v w

theorem algebraMap_apply_of_liesOver (x : v.Completion) :
    algebraMap v.Completion w.Completion x = map v w x := by
  rw [algebraMap_eq_of_liesOver]

theorem algebra_eq_of_liesOver : ‹_› = algebraOfLiesOver v w :=
  algebra_eq v w

end LiesOver

end Completion

end AbsoluteValue
