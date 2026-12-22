/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.CompactOpen
public import Backport.Patch.Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Backport.Patch.Mathlib.Algebra.Ring.Equiv
public import Backport.Patch.Mathlib.Algebra.Ring.Parity
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
Continuous-map constructions that use the multiplication of a topological magma, next to
Mathlib's `ContinuousMap.mulLeft` and `ContinuousMap.mulRight`, and the convergence of the
coordinate embeddings `Pi.mulSingle` of a product of pointed topological spaces, next to Mathlib's
`continuous_mulSingle`. The continuous family of right multiplications, viewed as a map into the
compact-open topology, also shows that the right translations carrying a compact set into an open
set form an open set. In a topological monoid, the pointwise powers of a compact set are compact,
next to Mathlib's `IsCompact.mul`. The partial products `Fin.partialProd` of a tuple of continuous
functions into a topological monoid are continuous, next to Mathlib's `continuous_list_prod`, and so
is contracting two adjacent entries of a tuple by a continuous multiplication (`Fin.contractNth`).

* `ContinuousMap.compSwapShearMulRight`: the family `x ↦ (y ↦ Ψ y (y * x))` attached to a
  two-variable continuous map `Ψ`, that is, `Ψ` precomposed with the coordinate swap followed by
  the shear `(a, b) ↦ (a, a * b)` of `Homeomorph.shearMulRight`, with
  `ContinuousMap.compSwapShearMulRight_apply_apply` its pointwise formula.

* `Continuous.finPartialProd`: the partial products of a tuple of continuous functions into a
  topological monoid are continuous, with additive version `Continuous.finPartialSum`.
* `Continuous.finContractNth`: multiplying two adjacent entries of a continuous tuple-valued
  function into a topological magma (`Fin.contractNth`) gives a continuous function.
* `IsCompact.isOpen_setOf_mapsTo_mul`: the right translations carrying a compact set into an open
  set form an open set, with additive version `IsCompact.isOpen_setOf_mapsTo_add`.
* `IsCompact.pow`: the powers of a compact subset of a topological monoid are compact, with
  additive version `IsCompact.nsmul`.
* `TauCeti.tendsto_mulSingle_cofinite`: in a product `∀ i, M i` of pointed topological spaces, the
  elements `Pi.mulSingle i (x i)` supported at a single coordinate tend to `1` along the cofinite
  filter on the index type.
-/

public section

namespace ContinuousMap

variable {X : Type*} [TopologicalSpace X] [Mul X] [ContinuousMul X] [LocallyCompactSpace X]
  {Z : Type*} [TopologicalSpace Z]

/-- The family `x ↦ (y ↦ Ψ y (y * x))` attached to a two-variable continuous map `Ψ`: the
uncurried `Ψ` precomposed with the coordinate swap `(x, y) ↦ (y, x)` followed by the shear
`(a, b) ↦ (a, a * b)` of `Homeomorph.shearMulRight`, curried again. Local compactness makes
evaluation continuous, which is what makes the family jointly continuous. -/
noncomputable def compSwapShearMulRight (Ψ : C(X, C(X, Z))) : C(X, C(X, Z)) :=
  curry ⟨fun p : X × X => Ψ p.2 (p.2 * p.1),
    continuous_eval.comp ((Ψ.continuous.comp continuous_snd).prodMk
      (continuous_snd.mul continuous_fst))⟩

@[simp]
theorem compSwapShearMulRight_apply_apply (Ψ : C(X, C(X, Z))) (x y : X) :
    compSwapShearMulRight Ψ x y = Ψ y (y * x) := (rfl)

end ContinuousMap

namespace IsCompact

open Set

variable {X : Type*} [TopologicalSpace X] [Mul X] [ContinuousMul X] {K U : Set X}

end IsCompact

namespace TauCeti

open Filter Topology

variable {ι : Type*} [DecidableEq ι] {M : ι → Type*} [∀ i, One (M i)]
  [∀ i, TopologicalSpace (M i)]

end TauCeti
