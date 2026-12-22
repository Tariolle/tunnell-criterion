/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZMod
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ContinuousCohomologyIso
public import Mathlib.Topology.Algebra.MulAction
public import Backport.Patch.Mathlib.Data.Sym.Sym2
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.GroupTheory.Subgroup.Simple
public import Backport.Patch.Mathlib.LinearAlgebra.Pi
public import Backport.Patch.Mathlib.RingTheory.Ideal.Maps
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
Continuous Galois cohomology on `Field.absoluteGaloisGroup F` uses bundled representations
`A : TopRep R (Field.absoluteGaloisGroup F)` (and in particular `A : TauCeti.GalRep n F`, that is,
`TopRep (ZMod n) (Field.absoluteGaloisGroup F)`) with Mathlib's `continuousCohomology`. Arithmetic
applications—such as `(Fˢ)ˣ` for the Brauer group, Kummer modules, elliptic-curve torsion, and
unramified local duality—instead work with discrete `AbsoluteGaloisGroup F`-modules `M` equipped
with a `Module R M` instance and explicit low-degree cohomology `H⁰`, `H¹`, `H²`.

This file builds the shared bridge between the two for an arbitrary field `F` and topological scalar
ring `R`:

* `TauCeti.GalRep`: `TopRep (ZMod n) (Field.absoluteGaloisGroup F)`.
* `TauCeti.galRepOfModule`: restricts the `AbsoluteGaloisGroup F`-action on a discrete `R`-module
  `M` along `TauCeti.absoluteGaloisGroupRestrictEquiv F` to obtain an object of
  `TopRep R (Field.absoluteGaloisGroup F)`, together with `galRepOfModuleEquiv`,
  `galRepOfModuleEquiv_smul`, and `galRepOfModuleH0Equiv` / `H1Equiv` / `H2Equiv`.
-/

public noncomputable section

namespace TauCeti

open CategoryTheory ContCohomology

universe u

section Module

variable (R : Type*) [Ring R] [TopologicalSpace R] (F : Type u) [Field F]
  (M : Type u) [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction (AbsoluteGaloisGroup F) M] [SMulCommClass (AbsoluteGaloisGroup F) R M]
  [ContinuousSMul R M]

/-- **Bundle a discrete `AbsoluteGaloisGroup F`-module with an `R`-module structure as an object of
`TopRep R (Field.absoluteGaloisGroup F)`**, restricting the Galois action along
`TauCeti.absoluteGaloisGroupRestrictEquiv F`. -/
def galRepOfModule : TopRep.{u} R (Field.absoluteGaloisGroup F) :=
  TopRep.res
    (absoluteGaloisGroupRestrictEquiv F : Field.absoluteGaloisGroup F →* AbsoluteGaloisGroup F)
    (ofDiscreteModule R (AbsoluteGaloisGroup F) M)

/-- The carrier of `galRepOfModule R F M` has the discrete topology. -/
instance : DiscreteTopology (galRepOfModule R F M).V :=
  inferInstanceAs (DiscreteTopology M)

/-- The coefficient dictionary `M ≃+ (galRepOfModule R F M).V`. -/
def galRepOfModuleEquiv : M ≃+ (galRepOfModule R F M).V :=
  AddEquiv.refl M

/-- **The coefficient dictionary is equivariant**: `g ∈ Field.absoluteGaloisGroup F` acts on
`galRepOfModule R F M` as its restriction to the separable closure acts on `M`. -/
@[simp]
theorem galRepOfModuleEquiv_smul (g : Field.absoluteGaloisGroup F) (x : M) :
    galRepOfModuleEquiv R F M (absoluteGaloisGroupRestrictEquiv F g • x) =
      (galRepOfModule R F M).ρ g (galRepOfModuleEquiv R F M x) :=
  (ofDiscreteModule_ρ_apply_apply (R := R)
      (absoluteGaloisGroupRestrictEquiv F g) x).symm.trans
    (ContRepresentation.restrict_apply_apply
      (ofDiscreteModule R (AbsoluteGaloisGroup F) M).ρ
      (absoluteGaloisGroupRestrictEquiv F :
        Field.absoluteGaloisGroup F →* AbsoluteGaloisGroup F) g x).symm

attribute [local instance] TopRep.distribMulAction

variable [ContinuousSMul (AbsoluteGaloisGroup F) M]

/-- `galRepOfModule R F M` is smooth and discrete when `AbsoluteGaloisGroup F` acts continuously
on `M`. -/
theorem isSmoothDiscrete_galRepOfModule :
    IsSmoothDiscrete R (galRepOfModule R F M) :=
  (ofDiscreteModule_isSmoothDiscrete R (AbsoluteGaloisGroup F) M).res
    (absoluteGaloisGroupRestrictEquiv F).continuous

attribute [local instance] TopRep.distribMulAction

/-- The action of `Field.absoluteGaloisGroup F` on `galRepOfModule R F M` is continuous. -/
instance : ContinuousSMul (Field.absoluteGaloisGroup F) (galRepOfModule R F M).V :=
  (isSmoothDiscrete_galRepOfModule R F M).continuousSMul

/-- **Degree-one cohomology comparison** between explicit `H¹(AbsoluteGaloisGroup F, M)` and
`continuousCohomology 1 (galRepOfModule R F M)`. -/
def galRepOfModuleH1Equiv :
    H1 (AbsoluteGaloisGroup F) M ≃+ continuousCohomology 1 (galRepOfModule R F M) :=
  (explicitMap1Equiv (AbsoluteGaloisGroup F) M (Field.absoluteGaloisGroup F)
      (galRepOfModule R F M).V (absoluteGaloisGroupRestrictEquiv F)
      (galRepOfModuleEquiv R F M) continuous_of_discreteTopology
      continuous_of_discreteTopology
      fun g x ↦ (galRepOfModuleEquiv_smul R F M g x).trans
        (TopRep.distribMulAction_smul _ g _).symm).trans
    (galRepOfModule R F M).explicitH1AddEquivContinuousCohomologyOfDiscrete

/-- **Degree-two cohomology comparison** between explicit `H²(AbsoluteGaloisGroup F, M)` and
`continuousCohomology 2 (galRepOfModule R F M)`. -/
def galRepOfModuleH2Equiv :
    H2 (AbsoluteGaloisGroup F) M ≃+ continuousCohomology 2 (galRepOfModule R F M) :=
  (explicitMap2Equiv (AbsoluteGaloisGroup F) M (Field.absoluteGaloisGroup F)
      (galRepOfModule R F M).V (absoluteGaloisGroupRestrictEquiv F)
      (galRepOfModuleEquiv R F M) continuous_of_discreteTopology
      continuous_of_discreteTopology
      fun g x ↦ (galRepOfModuleEquiv_smul R F M g x).trans
        (TopRep.distribMulAction_smul _ g _).symm).trans
    (galRepOfModule R F M).explicitH2AddEquivContinuousCohomologyOfDiscrete

end Module

end TauCeti
