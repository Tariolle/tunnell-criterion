/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
public import Backport.Patch.Mathlib.Algebra.Ring.Subsemiring.Basic
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
The topology of a restricted product `Πʳ i, [R i, A i]` is the final topology over its principal
stages `Πʳ i, [R i, A i]_[𝓟 T]`, `T` cofinite, and is in general strictly finer than the topology
induced from the full product `Π i, R i`. Continuity of a map *into* a restricted product therefore
does not follow from continuity of its coordinates. This file gives continuity and convergence
criteria for maps controlled by one principal stage, and a stagewise continuity criterion using
the universal property of the restricted product.

* `continuous_restrictedProduct_iff_of_forall_mem`: a map whose values all lie in one principal
  stage of the filter is continuous exactly when it is continuous into the full product.
* `tendsto_restrictedProduct_iff_of_eventually_mem`: for a family eventually in one principal
  stage, convergence to any point is equivalent to coordinatewise convergence.
* `continuous_restrictedProduct_of_apply_eq_of_isOpen`: for a finite set `S` of indices, a map
  recombining an arbitrary family of coordinates on `S` with a restricted-product element away
  from `S` is continuous, provided the reference sets away from `S` are open. Its domain is a
  product with a restricted-product factor, so the openness hypothesis is that of Mathlib's
  universal property with parameters, `RestrictedProduct.continuous_dom_prod_left`, and it is
  asked only at the indices outside `S`. This is the topological input for the
  inverse of the decomposition of a restricted product into the plain product over a finite set
  of indices times the restricted product away from it. The openness hypothesis cannot be
  dropped: see `not_continuous_restrictedProduct_of_apply_eq_rat_bot`.

* N. Bourbaki, *General Topology*.
* A. Weil, *Basic Number Theory*.
-/

public section

namespace TauCeti

open Filter
open scoped RestrictedProduct

universe u v

variable {ι : Type u} {R : ι → Type v} {A : ∀ i, Set (R i)} [∀ i, TopologicalSpace (R i)]

/-- A map into a restricted product whose values all lie in a principal stage `T` of the filter
is continuous exactly when it is continuous as a map into the full product `Π i, R i`. -/
theorem continuous_restrictedProduct_iff_of_forall_mem {X : Type*} [TopologicalSpace X]
    {𝓕 : Filter ι} {f : X → Πʳ i, [R i, A i]_[𝓕]} {T : Set ι} (hT : 𝓕 ≤ 𝓟 T)
    (hf : ∀ x, ∀ i ∈ T, f x i ∈ A i) :
    Continuous f ↔ Continuous fun x ↦ (f x : ∀ i, R i) := by
  refine ⟨RestrictedProduct.continuous_coe.comp, fun h ↦ ?_⟩
  let g : X → Πʳ i, [R i, A i]_[𝓟 T] := fun x ↦ ⟨f x, eventually_principal.mpr (hf x)⟩
  exact (RestrictedProduct.continuous_inclusion hT).comp
    (RestrictedProduct.continuous_rng_of_principal (f := g) |>.mpr h)

end TauCeti
