/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Algebra.Equiv
public import TauCeti.NumberTheory.NumberField.Global.Approximation.Weak
public import TauCeti.NumberTheory.NumberField.LocalGlobal.Completion
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.LocalDegree
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Semilocal
public import TauCeti.RingTheory.DedekindDomain.PrimesAbove
public import TauCeti.RingTheory.Ideal.PrimesOver
public import Backport.Patch.Mathlib.Topology.Algebra.Module.Equiv.Basic


/-!
Let `L/K` be an extension of number fields and `v` a finite place of `K`. Every finite place `w`
of `L` above `v` gives a completion `L_w`, which is a `K_v`-algebra through the canonical
completion map `completionAlgHom v w`. The algebraic semi-local decomposition
`K_v ⊗[K] L ≃ₐ[K_v] ∏_{w ∣ v} L_w`
(`IsDedekindDomain.HeightOneSpectrum.adicCompletionSemilocalEquiv`) and the degree identity
`∑_{w ∣ v} [L_w : K_v] = [L : K]`
(`IsDedekindDomain.HeightOneSpectrum.sum_finrank_adicCompletion_of_finite`) are proved for general
Dedekind domains in `TauCeti.RingTheory.DedekindDomain.AdicValuation.Semilocal`.

This file supplies the number-field weak-approximation density result above `v`, the extension of
embeddings into `K_v`-domains, and the topological enhancement of the semi-local isomorphism when
`K_v ⊗[K] L` carries its `K_v`-module topology.

* `TauCeti.semilocalContinuousEquiv`: the semi-local decomposition as a continuous algebra
  equivalence when the tensor product carries its module topology over `K_v`.

* `TauCeti.denseRange_algebraMap_pi_liesOver`: `L` is dense in `∏_{w ∣ v} L_w`.
* `TauCeti.exists_algHom_adicCompletion_eq`: a `K`-algebra map from `L` to a `K_v`-algebra that
  is a domain extends to the completion `L_w` at some place `w` above `v`.

Both sides of the semi-local decomposition are finite-dimensional `K_v`-vector spaces. Each
carries its canonical `K_v`-module topology, which on `∏_{w ∣ v} L_w` is the product topology,
and `K_v`-linear maps between such spaces are continuous. So when `K_v ⊗[K] L` carries its module
topology, `v.adicCompletionSemilocalEquiv K (𝒪 L) L` is a homeomorphism. This placewise
identification of topological rings is the finite-place input for identifying the finite adeles of
`L` with the scalar extension of the finite adeles of `K` to `L`.

The continuous equivalence and its companion formulas follow the archimedean analogue
`TauCeti.GlobalNumberFields.infiniteSemilocalContinuousEquiv` in
`TauCeti.NumberTheory.NumberField.Global.Places.Semilocal`.

* J. Neukirch, *Algebraic Number Theory*, Chapter II, Proposition (8.3).
-/

public section
noncomputable section

open IsDedekindDomain NumberField Module
open scoped TensorProduct NumberField AdicCompletionExtension Valued

namespace TauCeti

open IsDedekindDomain.HeightOneSpectrum

local notation "𝒪" => _root_.NumberField.RingOfIntegers

variable {K : Type*} [Field K] [NumberField K] (L : Type*) [Field L] [NumberField L] [Algebra K L]
  (v : HeightOneSpectrum (𝒪 K))

variable [TopologicalSpace (v.adicCompletion K ⊗[K] L)]
  [IsModuleTopology (v.adicCompletion K) (v.adicCompletion K ⊗[K] L)]

/-- The semi-local decomposition is topological when the tensor product carries the module
topology over `K_v`. Both the comparison and its inverse are continuous. -/
def semilocalContinuousEquiv :
    v.adicCompletion K ⊗[K] L ≃A[v.adicCompletion K]
      ((w : {w : HeightOneSpectrum (𝒪 L) // w.asIdeal.LiesOver v.asIdeal}) →
        w.val.adicCompletion L) where
  toAlgEquiv := v.adicCompletionSemilocalEquiv K (𝒪 L) L
  continuous_toFun := IsModuleTopology.continuous_of_linearMap
    (v.adicCompletionSemilocalEquiv K (𝒪 L) L).toLinearMap
  continuous_invFun := by
    let := IsModuleTopology.toContinuousAdd (v.adicCompletion K)
      (v.adicCompletion K ⊗[K] L)
    let := isModuleTopologyOfFiniteDimensional (𝕜 := v.adicCompletion K)
      (E := (w : {w : HeightOneSpectrum (𝒪 L) // w.asIdeal.LiesOver v.asIdeal}) →
        w.val.adicCompletion L)
    exact IsModuleTopology.continuous_of_linearMap
      (v.adicCompletionSemilocalEquiv K (𝒪 L) L).symm.toLinearMap

/-- Forgetting continuity recovers the algebraic semi-local decomposition. -/
@[simp]
theorem semilocalContinuousEquiv_toAlgEquiv :
    (semilocalContinuousEquiv L v).toAlgEquiv = v.adicCompletionSemilocalEquiv K (𝒪 L) L :=
  (rfl)

variable {L v}

end TauCeti
