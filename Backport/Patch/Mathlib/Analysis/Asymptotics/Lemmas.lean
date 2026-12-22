/-
Copyright (c) 2019 Jeremy Avigad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Avigad, Yury Kudryashov

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Asymptotics.Ring
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.Normed.MulAction
public import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Backport.Patch.Mathlib.Algebra.Algebra.Hom
public import Backport.Patch.Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Backport.Patch.Mathlib.Algebra.FreeMonoid.Basic
public import Backport.Patch.Mathlib.Algebra.Group.Prod
public import Backport.Patch.Mathlib.Algebra.Order.Group.Action
public import Backport.Patch.Mathlib.Algebra.Order.Hom.MonoidWithZero
public import Backport.Patch.Mathlib.Algebra.Ring.Equiv
public import Backport.Patch.Mathlib.Algebra.Ring.GeomSum
public import Backport.Patch.Mathlib.Algebra.Ring.Parity
public import Backport.Patch.Mathlib.Algebra.Ring.Prod
public import Backport.Patch.Mathlib.Algebra.Ring.Subsemiring.Basic
public import Backport.Patch.Mathlib.Algebra.Ring.Subsemiring.Defs
public import Backport.Patch.Mathlib.Basic.Unique
public import Backport.Patch.Mathlib.Data.EReal.Basic
public import Backport.Patch.Mathlib.Data.Subtype
public import Backport.Patch.Mathlib.LinearAlgebra.Pi
public import Backport.Patch.Mathlib.LinearAlgebra.Prod
public import Backport.Patch.Mathlib.Logic.Equiv.Prod
public import Backport.Patch.Mathlib.Logic.Equiv.Set
public import Backport.Patch.Mathlib.Order.Fin.Basic
public import Backport.Patch.Mathlib.Order.Hom.Basic
public import Backport.Patch.Mathlib.Order.RelIso.Basic
public import Backport.Patch.Mathlib.Order.Setoid.Basic
public import Backport.Patch.Mathlib.SetTheory.Cardinal.Finite
public import Backport.Patch.Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Backport.Patch.Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Backport.Patch.Mathlib.Topology.Constructions
public import Backport.Patch.Mathlib.Topology.Constructions.SumProd
public import Backport.Patch.Mathlib.Topology.UniformSpace.Equiv

/- Declarations of `Mathlib.Analysis.Asymptotics.Lemmas` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


/-!
# Further basic lemmas about asymptotics
-/

public section

open Set Filter

open scoped Topology

namespace Asymptotics

variable {α : Type*} {β : Type*} {E : Type*} {F : Type*} {G : Type*} {E' : Type*}
  {F' : Type*} {G' : Type*} {E'' : Type*} {F'' : Type*} {E''' : Type*}
  {R : Type*} {𝕜 : Type*} {𝕜' : Type*}

variable [Norm E] [Norm F] [Norm G]
variable [SeminormedAddCommGroup E'] [SeminormedAddCommGroup F'] [SeminormedAddCommGroup G']
  [NormedAddCommGroup E''] [NormedAddCommGroup F''] [SeminormedRing R]
  [SeminormedAddGroup E''']

variable [NormedDivisionRing 𝕜] [NormedDivisionRing 𝕜']
variable {c c' c₁ c₂ : ℝ} {f : α → E} {g : α → F}
variable {f' : α → E'} {g' : α → F'}
variable {f'' : α → E''} {g'' : α → F''}
variable {l : Filter α}

section

variable (F)
variable [One F] [NormOneClass F]

end

theorem _root_.ContinuousAt.isTheta {α F : Type*} {E : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [One F] [NormOneClass F] [TopologicalSpace α]
    {f : α → E} {x : α} (hcont : ContinuousAt f x) (hne : f x ≠ 0) :
    f =Θ[𝓝 x] (fun _ ↦ (1 : F)) := by
  refine ⟨hcont.tendsto.isBigO_one F, ?_⟩
  rw [isBigO_const_left_iff_pos_le_norm <| ne_of_apply_ne (fun x ↦ ‖x‖) (by simp)]
  exact ⟨_, half_pos (norm_pos_iff.mpr hne), hcont.tendsto.norm.eventually_const_le (by simpa)⟩

section SMulConst

variable [Module R E'] [IsBoundedSMul R E']

variable [Module 𝕜 E'] [NormSMulClass 𝕜 E']

end SMulConst

section SMul

variable [Module R E'] [IsBoundedSMul R E'] [Module 𝕜' F'] [NormSMulClass 𝕜' F']
variable {k₁ : α → R} {k₂ : α → 𝕜'}

end SMul

section Prod
variable {ι : Type*}

end Prod

section div_tendsto_infty

variable {𝕜 : Type*} [NormedField 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [OrderTopology 𝕜]
  {l : Filter α} {f g : α → 𝕜}

end div_tendsto_infty

section ExistsMulEq

variable {u v : α → 𝕜}

end ExistsMulEq

end Asymptotics

open Asymptotics

namespace OpenPartialHomeomorph

variable {α : Type*} {β : Type*} [TopologicalSpace α] [TopologicalSpace β]
variable {E : Type*} [Norm E] {F : Type*} [Norm F]

end OpenPartialHomeomorph

namespace Homeomorph

variable {α : Type*} {β : Type*} [TopologicalSpace α] [TopologicalSpace β]
variable {E : Type*} [Norm E] {F : Type*} [Norm F]

open Asymptotics

end Homeomorph

namespace ContinuousOn

variable {α E F : Type*} [TopologicalSpace α] {s : Set α} {f : α → E} {c : F}

section IsBigO

variable [SeminormedAddGroup E] [Norm F]

end IsBigO

section IsBigORev

variable [NormedAddGroup E] [SeminormedAddGroup F]

end IsBigORev

end ContinuousOn
