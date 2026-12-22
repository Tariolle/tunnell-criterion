/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import TauCeti.RingTheory.AdicCompletion.Pi
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.TensorProduct.Finite
import TauCeti.RingTheory.AdicCompletion.Pow
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import TauCeti.RingTheory.Ideal.GoingUp
public import Backport.Patch.Mathlib.CategoryTheory.Linear.Basic
public import Backport.Patch.Mathlib.GroupTheory.Subgroup.Simple
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
Over an `I`-adically complete Noetherian ring, every finitely generated module is `I`-adically
complete. Precompleteness passes along surjective linear maps, because the adic completion functor
preserves surjections; a finite module is a quotient of a finite free module, which is complete by
`IsAdicComplete.pi`. Dually, adic separatedness passes along injective linear maps, hence to
submodules and to arbitrary free modules over an `I`-adically separated ring. Over a Noetherian
ring, Hausdorffness of all finite modules is the Krull intersection theorem
(`IsHausdorff.of_le_jacobson`), available because `I` lies in the Jacobson radical of a complete
ring.

This is what makes a finite algebra over a complete Noetherian ring Henselian along the extended
ideal, the input for lifting idempotents in such an algebra.

Over any commutative ring, the completion of a finite module is generated over the completed ring
by the image of the module, so linear maps over the completed ring out of it are determined by
their restrictions to the module.

* `IsHausdorff.of_injective`: adic Hausdorffness passes along an injective linear map, hence to
  every submodule (`Submodule.isHausdorff`) and to every free module (`IsHausdorff.of_free`).
* `IsPrecomplete.of_surjective`: adic precompleteness passes along a surjective linear map.
* `IsPrecomplete.of_finite`: a finite module over an adically precomplete ring is precomplete.
* `Module.Finite.of_finite_quotient_smul_top`: Nakayama's lemma for complete rings, an adically
  separated module over an adically precomplete ring is finite once its reduction is.
* `IsAdicComplete.of_finite`: a finite module over an adically complete Noetherian ring is
  complete.
* `IsAdicComplete.of_finite_projective`: a finite projective module over an adically complete
  ring is complete, without a Noetherian hypothesis.
* `IsPrecomplete.of_finite_of_isLocalRing`: a finite local algebra over a precomplete local ring
  is precomplete at its own maximal ideal, without a Noetherian hypothesis.
* `IsAdicComplete.of_finite_of_isLocalRing`: a finite local algebra over a complete Noetherian
  local ring is complete at its own maximal ideal.
* `AdicCompletion.linearMap_ext_of_finite`: a linear map over the completion out of the completion
  of a finite module is determined on the image of the module, since
  `AdicCompletion.ofTensorProduct` is surjective.
* `AdicCompletion.finite`: the `I`-adic completion of a finite `R`-module is a finite module over
  `AdicCompletion I R`.

* M. F. Atiyah, I. G. Macdonald, *Introduction to Commutative Algebra*, Chapter 10.
-/

public section

open AdicCompletion

variable {R : Type*} [CommRing R] (I : Ideal R) {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- Adic precompleteness passes along a surjective linear map: the adic completion functor
preserves surjections. -/
theorem IsPrecomplete.of_surjective [IsPrecomplete I M] (f : M →ₗ[R] N)
    (hf : Function.Surjective f) : IsPrecomplete I N := by
  refine AdicCompletion.of_surjective_iff.mp fun y ↦ ?_
  obtain ⟨z, rfl⟩ := map_surjective I hf y
  obtain ⟨x, rfl⟩ := AdicCompletion.of_surjective I M z
  exact ⟨f x, (map_of I f x).symm⟩

variable (M)

/-- A finite module over an `I`-adically precomplete ring is `I`-adically precomplete. -/
theorem IsPrecomplete.of_finite [IsPrecomplete I R] [Module.Finite R M] : IsPrecomplete I M := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  exact IsPrecomplete.of_surjective I f hf

/-- **Nakayama's lemma for adically complete rings**: an `I`-adically separated module over an
`I`-adically precomplete ring is finite as soon as its reduction modulo `I` is. Lifting finitely
many generators of `M ⧸ I • M` gives a map from a finite free module which is surjective modulo
`I`, hence surjective (`surjective_of_mkQ_comp_surjective`). No Noetherian hypothesis is needed. -/
theorem Module.Finite.of_finite_quotient_smul_top [IsPrecomplete I R] [IsHausdorff I M]
    [Module.Finite R (M ⧸ (I • ⊤ : Submodule R M))] : Module.Finite R M := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R (M ⧸ (I • ⊤ : Submodule R M))
  obtain ⟨g, hg⟩ := Module.projective_lifting_property (I • ⊤ : Submodule R M).mkQ f
    (Submodule.mkQ_surjective _)
  have : IsPrecomplete I (Fin n → R) := .of_finite I _
  exact .of_surjective g (surjective_of_mkQ_comp_surjective (I := I) (hg ▸ hf))
