/-
Copyright (c) 2026 Yunzhou Xie. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edison Xie

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.RepresentationTheory.Continuous.Basic
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.Topology.Algebra.Module.Equiv
public import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.CategoryTheory.Category.Init
public import Backport.Patch.Mathlib.Algebra.Algebra.Hom
public import Backport.Patch.Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Backport.Patch.Mathlib.Algebra.FreeMonoid.Basic
public import Backport.Patch.Mathlib.Algebra.Group.Prod
public import Backport.Patch.Mathlib.Algebra.MonoidAlgebra.Defs
public import Backport.Patch.Mathlib.Algebra.Order.Group.Action
public import Backport.Patch.Mathlib.Algebra.Order.Hom.MonoidWithZero
public import Backport.Patch.Mathlib.Algebra.Polynomial.Basic
public import Backport.Patch.Mathlib.Algebra.Polynomial.Coeff
public import Backport.Patch.Mathlib.Algebra.Polynomial.Degree.Operations
public import Backport.Patch.Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Backport.Patch.Mathlib.Algebra.Ring.Equiv
public import Backport.Patch.Mathlib.Algebra.Ring.GeomSum
public import Backport.Patch.Mathlib.Algebra.Ring.Parity
public import Backport.Patch.Mathlib.Algebra.Ring.Prod
public import Backport.Patch.Mathlib.Algebra.Ring.Subsemiring.Basic
public import Backport.Patch.Mathlib.Algebra.Ring.Subsemiring.Defs
public import Backport.Patch.Mathlib.Algebra.Star.Module
public import Backport.Patch.Mathlib.Algebra.Star.StarAlgHom
public import Backport.Patch.Mathlib.Basic.Unique
public import Backport.Patch.Mathlib.Data.Matrix.Basic
public import Backport.Patch.Mathlib.Data.Subtype
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.Constructions
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.Defs
public import Backport.Patch.Mathlib.LinearAlgebra.Pi
public import Backport.Patch.Mathlib.LinearAlgebra.Prod
public import Backport.Patch.Mathlib.LinearAlgebra.TensorProduct.Tower
public import Backport.Patch.Mathlib.Logic.Equiv.Prod
public import Backport.Patch.Mathlib.Logic.Equiv.Set
public import Backport.Patch.Mathlib.Order.Fin.Basic
public import Backport.Patch.Mathlib.Order.Hom.Basic
public import Backport.Patch.Mathlib.Order.RelIso.Basic
public import Backport.Patch.Mathlib.Order.Setoid.Basic
public import Backport.Patch.Mathlib.RingTheory.Ideal.Maps
public import Backport.Patch.Mathlib.RingTheory.Ideal.Quotient.Operations
public import Backport.Patch.Mathlib.SetTheory.Cardinal.Finite
public import Backport.Patch.Mathlib.SetTheory.Ordinal.Arithmetic
public import Backport.Patch.Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Backport.Patch.Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Backport.Patch.Mathlib.Topology.Constructions
public import Backport.Patch.Mathlib.Topology.Constructions.SumProd
public import Backport.Patch.Mathlib.Topology.UniformSpace.Equiv

/- Declarations of `Mathlib.RepresentationTheory.Continuous.Basic` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


/-!
# Continuous representations

This file defines continuous representations of a monoid `G` on a `R`-module `V` and
related basic results.

## Main Results

* `ContRepresentation R G V` is the type of continuous representations of a monoid `G` on a
  `R`-module `V` which is a topological additive group. The monoid `G` is not assumed to have a
  topology, but for each element of `G`, the action on `V` is a continuous linear map.

* `ContIntertwiningMap π₁ π₂` is the type of continuous intertwining maps between two continuous
  representations `π₁` and `π₂`.

* `ContRepresentation.coind φ π`. If `H` is a topological group, `G` is a group with a topology,
  `φ : G →ₜ* H` is a continuous homomorphism and `π` is a continuous representation of `G` on
  `V`, then `π.coind φ` is the coinduced continuous representation of `H` on the submodule of
  `C(H, V)` of functions `f` satisfying `f (φ g * h) = π g (f h)` for all `g : G` and `h : H`.

* `ContRepresentation.coind₁ π`. If `π` is a continuous representation of a topological group `G` on
  `V` then `π.coind₁` is the continuous representation of `G` on `C(G, V)` in which `g : G` acts by
  `f ↦ (x ↦ π g (f (g⁻¹ * x)))`. The functor `coind₁` is used to construct a resolution of `π` of
  the form `0 → π → π.coind₁ → π.coind₁.coind₁ → π.coind₁.coind₁.coind₁ → ...`, which is used in
  the definition of `continuousCohomology`.

* `ContRepresentation.coind₁Equivcoind`. In the case that the action `G × V → V` is continuous,
  `π.coind₁` is isomorphic to the coinduction along `1 : Unit →ₜ* G` of the trivial representation
  of the trivial group on `V`.

* `ContIntertwiningMap.mapInvariantsOfRes φ f` is the continuous linear map
  `π.invariants →L[R] π'.invariants` induced by a monoid homomorphism `φ : H →* G` and a
  continuous intertwining map `f : π.restrict φ →ⁱL π'`.

* `ContRepresentation.coind₁ResMap φ f` is the continuous intertwining map
  `π.coind₁.restrict φ →ⁱL π'.coind₁` induced by a continuous group homomorphism `φ : H →ₜ* G`
  and a continuous intertwining map `f : π.restrict φ →ⁱL π'`, given by `F ↦ f ∘ F ∘ φ`.

## Tags
continuous representation, algebra
-/

@[expose] public section

variable (R G V W U : Type*) [Monoid G] [Ring R] [AddCommGroup V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [Module R V] [AddCommGroup W] [TopologicalSpace W]
  [IsTopologicalAddGroup W] [Module R W] [AddCommGroup U] [Module R U] [TopologicalSpace U]
  [IsTopologicalAddGroup U]

variable {R G V W U}

namespace ContIntertwiningMap

open ContRepresentation

variable {π₁ : ContRepresentation R G V} {π₂ : ContRepresentation R G W}
  {π₃ : ContRepresentation R G U}

@[simp]
lemma comp_id (f : π₁ →ⁱL π₂) : f.comp .id = f := rfl

@[simp]
lemma id_comp (f : π₁ →ⁱL π₂) : ContIntertwiningMap.id.comp f = f := rfl

section SMul

variable {S : Type*} [DistribSMul S W] [SMulCommClass R S W]
  [ContinuousConstSMul S W] [LinearMap.CompatibleSMul W W S R]

end SMul

section addcommgroup

variable {S : Type*} [Monoid S] [DistribMulAction S W] [SMulCommClass R S W]
  [ContinuousConstSMul S W] [LinearMap.CompatibleSMul W W S R]

end addcommgroup

end ContIntertwiningMap

namespace ContRepresentation

namespace Equiv

variable {ρ : ContRepresentation R G V} {σ : ContRepresentation R G W}
  {τ : ContRepresentation R G U} (φ : Equiv ρ σ)

open ContinuousLinearMap

end Equiv

-- provided for rewrite, this lemma should be used when `mapInvariants` is
-- applied to `(homogeneousCochains X).X 0`

variable {H : Type*} [Monoid H]

variable {π : ContRepresentation R G V} {π' : ContRepresentation R H W}

-- provided for rewriting

-- TODO : define `IsTopologicalMonoid` and then replace `Homeomorph.mulLeft g⁻¹` with the
-- `ContinuousMap.mulRight g` to make `coind₁` work for monoids.
variable {G H : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace R]
  [ContinuousSMul R V] [ContinuousSMul R W] [Group H] [TopologicalSpace H]
  (φ : G →ₜ* H) (π : ContRepresentation R G V)

variable [IsTopologicalGroup H]

@[simp] lemma coind_apply_coe_apply (h : H) (f : π.coindV φ) (x : H) :
    (coind φ π h f).val x = f.val (x * h) := rfl

open ContinuousMap
variable [IsTopologicalGroup G]

section coind₁ResMap

variable [ContinuousSMul R U] {π' : ContRepresentation R H W} {π}

end coind₁ResMap

end ContRepresentation
