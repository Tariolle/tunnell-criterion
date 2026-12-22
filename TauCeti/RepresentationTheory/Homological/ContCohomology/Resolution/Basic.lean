/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.ContCohomology.Basic
public import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality
public import TauCeti.Algebra.Category.ModuleCat.Topology.Homology
public import Backport.Patch.Mathlib.CategoryTheory.Action.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.SplitEqualizer
public import Backport.Patch.Mathlib.CategoryTheory.Linear.Basic
public import Backport.Patch.Mathlib.RepresentationTheory.Continuous.Basic


/-!
Mathlib computes the continuous cohomology of a topological representation `X` from the coinduced
resolution `TopRep.resolutionX X n`, the iterated function space `C(G, C(G, …, C(G, X)))`, whose
differential `TopRep.d` is defined recursively by `d (n + 1) F x = F - d n (F x)`. This file
records the pointwise formulas that the recursion gives for the action and for the differential on
a successor level, and their consequence that evaluation at any point `x : G` contracts the
resolution: `d n (F x) + (d (n + 1) F) x = F`, summed over finitely many points. Evaluation at a
point is not `G`-equivariant, so the contraction does not descend to the invariants, which are the
homogeneous cochains; it is nevertheless what drives the acyclicity of coinduced modules, and a sum
of such contractions over suitably chosen points can descend.

In degree zero, the cocycle equation says that a homogeneous cochain is constant. The formula
`TopRep.homogeneousCochains.eq_d_zero_apply_of_d_eq_zero` records that the cochain is the constant
resolution element at its value at `1`.

A homogeneous cochain killed by the differential has a class in continuous cohomology,
`TopRep.cochainClass`. Constructions given by a cochain formula reach continuous cohomology through
it, and two such cocycles have the same class exactly when they differ by a homogeneous coboundary.

* `TopRep.resolutionFunctor`: a fixed degree of the coinduced resolution, as a functor.
* `TopRep.cochainClass`: the class in `continuousCohomology n X` of a homogeneous `n`-cochain whose
  differential vanishes.

* `TopRep.resolutionX_succ_ρ_apply_apply` and `TopRep.hom_d_succ_apply_apply`: the action and
  the differential on a successor level of the resolution, at a point.
* `TopRep.d_sum_apply_add_sum_d_apply`: evaluation at finitely many points, summed, contracts the
  coinduced resolution up to the number of points.
* `TopRep.resolutionX_add_self_eq_zero`: the resolution of coefficients that are their own
  additive inverses has the same property.
* `TopRep.homogeneousCochains.eq_d_zero_apply_of_d_eq_zero`: a homogeneous zero-cocycle is
  constant.
* `TopRep.homogeneousCochains.d_one_apply`: the differential of a homogeneous one-cochain,
  evaluated, is `(d a) g₀ g₁ g₂ = a g₁ g₂ - (a g₀ g₂ - a g₀ g₁)`; so a one-cocycle satisfies
  `a g₀ g₂ = a g₀ g₁ + a g₁ g₂` (`TopRep.homogeneousCochains.apply_eq_add_of_d_eq_zero`).
* `TopRep.homogeneousCochains.d_two_apply`: the differential of a homogeneous two-cochain,
  evaluated, is `(d a) g₀ g₁ g₂ g₃ = a g₁ g₂ g₃ - (a g₀ g₂ g₃ - (a g₀ g₁ g₃ - a g₀ g₁ g₂))`.
* `TopRep.eval_iCycles_eqToHom`: reading a cocycle transported along an equality of coefficient
  objects is the `cast` of reading the untransported cocycle.
* `TopRep.eqToHom_π_eq_cochainClass`: the transport of a class along an equality of coefficient
  objects is the class of the transported cocycle.
* `TopRep.cochainClass_add`, `TopRep.cochainClass_zero` and `TopRep.cochainClass_smul`: the class
  map is linear.
* `TopRep.cochainClass_eq_cochainClass_iff`: two homogeneous cocycles of positive degree have the
  same class exactly when their difference is a coboundary, and `TopRep.cochainClass_eq_of_sub_eq_d`
  is the direction that compares two explicit representatives.
* `TauCeti.ContinuousCohomology.map_cochainClass`: the map of a compatible pair on the class of a
  homogeneous cocycle.
-/

public section

namespace TopRep

noncomputable section

open CategoryTheory

universe u v w

variable (R : Type u) [Ring R] [TopologicalSpace R]
  (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The functor taking a representation to a fixed degree of its coinduced resolution. -/
@[expose, simps -isSimp obj map]
def resolutionFunctor (n : ℕ) :
    TopRep.{max v w} R G ⥤ TopRep.{max v w} R G where
  obj X := resolutionX X n
  map f := _root_.ContinuousCohomology.resolutionMap (ContinuousMonoidHom.id G) f n
  map_id X := _root_.ContinuousCohomology.resolutionMap_id X n
  map_comp f g := _root_.ContinuousCohomology.resolutionMap_comp
    (ContinuousMonoidHom.id G) (ContinuousMonoidHom.id G) f g n

attribute [simp] resolutionFunctor_obj
-- Let the generic functor laws simplify identities and composites first.
attribute [simp low] resolutionFunctor_map

end

variable {k G : Type*} [Ring k] [TopologicalSpace k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (X : TopRep k G)

/-- The action on a successor level of the coinduced resolution, at a point:
`(g • F) x = g • F (g⁻¹ * x)`. -/
@[simp]
theorem resolutionX_succ_ρ_apply_apply (n : ℕ) (g : G) (F : (resolutionX X (n + 1)).V) (x : G) :
    ((resolutionX X (n + 1)).ρ g F) x = (resolutionX X n).ρ g (F (g⁻¹ * x)) :=
  ContRepresentation.coind₁_apply_apply (resolutionX X n).ρ g F x

/-- The successor differential of the coinduced resolution, at a point:
`(d (n + 1) F) x = F - d n (F x)`. -/
@[simp]
theorem hom_d_succ_apply_apply (n : ℕ) (F : (resolutionX X (n + 1)).V) (x : G) :
    ((d X (n + 1)).hom F) x = F - (d X n).hom (F x) :=
  (rfl)

/-- **Summed evaluations contract the coinduced resolution up to a multiple.** For an element
`F : C(G, Xₘ)` of the degree `m + 1` term of the coinduced resolution and finitely many points
`σ i` of `G`, `dₘ (∑ᵢ F (σ i)) + ∑ᵢ (dₘ₊₁ F) (σ i) = |ι| • F`. Each summand is the identity
`dₘ (F x) + (dₘ₊₁ F) x = F` saying that evaluation at a point contracts the resolution. -/
theorem d_sum_apply_add_sum_d_apply {ι : Type*} [Fintype ι] (σ : ι → G) (m : ℕ)
    (F : (resolutionX X (m + 1)).V) :
    (d X m).hom (∑ i, (F : C(G, (resolutionX X m).V)) (σ i)) +
      ∑ i, ((d X (m + 1)).hom F : C(G, (resolutionX X (m + 1)).V)) (σ i) =
        Fintype.card ι • F := by
  rw [map_sum, ← Finset.sum_add_distrib]
  simp [hom_d_succ, ContIntertwiningMap.sub_apply]

variable {X}

/-! ### Classes of homogeneous cocycles -/

variable (X) (n : ℕ)

variable {X n}

end TopRep

namespace TauCeti.ContinuousCohomology

open CategoryTheory TopRep

universe u v w

variable {k : Type u} [Ring k] [TopologicalSpace k]
  {G H : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (φ : H →ₜ* G)
  {X : TopRep.{max v w} k G} {Y : TopRep.{max v w} k H}

end TauCeti.ContinuousCohomology
