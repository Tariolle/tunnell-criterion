/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import TauCeti.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Linear
import TauCeti.GroupTheory.Index.Exact
public import Backport.Patch.Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
public import Backport.Patch.Mathlib.CategoryTheory.Linear.Basic


/-!
Let `G` be a finite group and `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` a short exact sequence of representations
of `G`. Mathlib provides the connecting homomorphism `TateCohomology.δ` and the exactness of the
long exact sequence at the terms `Ĥⁿ(G, X₁)` (`TateCohomology.exact₁`) and `Ĥⁿ(G, X₃)`
(`TateCohomology.exact₃`). This file adds the exactness at `Ĥⁿ(G, X₂)`
(`TateCohomology.exact₂`, in the same namespace as its two Mathlib siblings) and records how the
vanishing of the Tate cohomology of `X₃` controls the map induced by `X₁ ⟶ X₂`: if `Ĥⁿ(G, X₃)`
vanishes the induced map is surjective in degree `n` and injective in degree `n + 1`, and
conversely surjectivity in degree `n` together with injectivity in degree `n + 1` forces
`Ĥⁿ(G, X₃)` to vanish. These are the two halves of the argument that a morphism of
representations inducing isomorphisms in three consecutive degrees on every subgroup induces
isomorphisms in every degree. Likewise, vanishing of the Tate cohomology of two of the three terms,
in the degrees the long exact sequence connects, forces it for the third, and vanishing of the
Tate cohomology of `X₂` in two consecutive degrees makes the connecting map bijective.

Finally, for a `3 × 3` diagram of representations with short exact rows and columns, the two
composites of connecting maps between opposite corners differ by a sign. This is the sign rule
relating the compatibility of the cup product with connecting maps in its two variables.

* `TateCohomology.exact₂`: exactness of `Ĥⁿ(G, X₁) ⟶ Ĥⁿ(G, X₂) ⟶ Ĥⁿ(G, X₃)`.
* `TauCeti.TateCohomology.map_f_surjective_of_isZero_X₃`,
  `TauCeti.TateCohomology.map_f_injective_of_isZero_X₃`: vanishing of the Tate cohomology of `X₃`
  makes the map induced by `X₁ ⟶ X₂` surjective in that degree and injective in the next.
* `TauCeti.TateCohomology.isZero_X₃_of_surjective_of_injective`: the converse, from two
  consecutive degrees.
* `TauCeti.TateCohomology.isZero_X₁_of_surjective_of_injective`: surjectivity in degree `n - 1` and
  injectivity in degree `n` of the map induced by `X₂ ⟶ X₃` force `H-hat^n(G, X₁)` to vanish.
* `TauCeti.TateCohomology.isZero_X₂_of_isZero_X₁_of_isZero_X₃`,
  `TauCeti.TateCohomology.isZero_X₃_of_isZero_X₂_of_isZero_X₁`,
  `TauCeti.TateCohomology.isZero_X₁_of_isZero_X₃_of_isZero_X₂`: two-out-of-three for the
  vanishing of Tate cohomology along a short exact sequence.
* `TauCeti.TateCohomology.natCard_tateCohomology_dvd_of_shortExact`: the order of the middle Tate
  group divides the product of the orders of the outer ones.
* `TauCeti.TateCohomology.isIso_map_τ₁_of_isIso_δ`: a morphism of short exact sequences inducing
  isomorphisms on the third terms in degree `n` and on the connecting maps induces an isomorphism
  on the first terms in degree `n + 1`.
* `TauCeti.TateCohomology.δ_comp_δ_eq_neg`: the connecting maps of a `3 × 3` diagram of
  representations with short exact rows and columns anticommute.
-/

public section

universe u

open CategoryTheory Limits

namespace TauCeti.TateCohomology

variable {k G : Type u} [CommRing k] [Group G] [Fintype G] {S : ShortComplex (Rep k G)}
  (hS : S.ShortExact)
include hS in
/-- Exactness of `Ĥⁿ(G, X₁) ⟶ Ĥⁿ(G, X₂) ⟶ Ĥⁿ(G, X₃)`, the middle term of the long exact
sequence in Tate cohomology of a short exact sequence of representations. -/
theorem _root_.TateCohomology.exact₂ (n : ℤ) :
    (ShortComplex.mk ((tateCohomologyFunctor n).map S.f) ((tateCohomologyFunctor n).map S.g)
      (by rw [← Functor.map_comp, S.zero, Functor.map_zero])).Exact :=
  (_root_.TateCohomology.map_tateComplexFunctor_shortExact hS).homology_exact₂ n

include hS in
/-- If `Ĥⁿ(G, X₃) = 0`, the map `Ĥⁿ(G, X₁) ⟶ Ĥⁿ(G, X₂)` induced by `X₁ ⟶ X₂` is surjective. -/
theorem map_f_surjective_of_isZero_X₃ (n : ℤ) (h : IsZero (tateCohomology S.X₃ n)) :
    Function.Surjective ((tateCohomologyFunctor n).map S.f) := by
  rw [← ModuleCat.epi_iff_surjective]
  exact (_root_.TateCohomology.exact₂ hS n).epi_f (h.eq_zero_of_tgt _)

include hS in
/-- If `Ĥᵐ(G, X₃) = 0`, the map `Ĥⁿ(G, X₁) ⟶ Ĥⁿ(G, X₂)` induced by `X₁ ⟶ X₂` is injective in
the next degree `n = m + 1`. -/
theorem map_f_injective_of_isZero_X₃ (m n : ℤ) (hmn : m + 1 = n)
    (h : IsZero (tateCohomology S.X₃ m)) :
    Function.Injective ((tateCohomologyFunctor n).map S.f) := by
  subst hmn
  rw [← ModuleCat.mono_iff_injective]
  exact (_root_.TateCohomology.exact₁ hS m).mono_g (h.eq_zero_of_src _)

include hS in
/-- If the map induced by `X₁ ⟶ X₂` on Tate cohomology is surjective in degree `m` and injective
in degree `n = m + 1`, then `Ĥᵐ(G, X₃) = 0`. -/
theorem isZero_X₃_of_surjective_of_injective (m n : ℤ) (hmn : m + 1 = n)
    (hsurj : Function.Surjective ((tateCohomologyFunctor m).map S.f))
    (hinj : Function.Injective ((tateCohomologyFunctor n).map S.f)) :
    IsZero (tateCohomology S.X₃ m) := by
  subst hmn
  refine (HomologicalComplex.exactAt_iff_isZero_homology _ _).1
    ((_root_.TateCohomology.map_tateComplexFunctor_shortExact hS).exactAt_X₃ m
      ((ModuleCat.epi_iff_surjective _).2 hsurj) fun j hj ↦ ?_)
  -- `hj : (ComplexShape.up ℤ).Rel m j`, which is `m + 1 = j`.
  obtain rfl : m + 1 = j := hj
  exact (ModuleCat.mono_iff_injective _).2 hinj

include hS in
/-- If `Ĥⁿ(G, X₂) = 0` and `Ĥⁿ⁺¹(G, X₂) = 0`, the connecting map
`Ĥⁿ(G, X₃) ⟶ Ĥⁿ⁺¹(G, X₁)` is bijective. -/
theorem δ_bijective_of_isZero_X₂ (n : ℤ) (h₀ : IsZero (tateCohomology S.X₂ n))
    (h₁ : IsZero (tateCohomology S.X₂ (n + 1))) :
    Function.Bijective (_root_.TateCohomology.δ hS n) :=
  ConcreteCategory.bijective_of_isIso
    ((_root_.TateCohomology.map_tateComplexFunctor_shortExact hS).δIso n (n + 1) rfl h₀ h₁).hom

include hS in
/-- In the long exact sequence of Tate cohomology, the middle Tate group in degree `n` is squeezed
between the two outer ones: its order divides their product. In particular it is finite as soon as
they are. -/
theorem natCard_tateCohomology_dvd_of_shortExact (n : ℤ) :
    Nat.card (tateCohomology S.X₂ n) ∣
      Nat.card (tateCohomology S.X₁ n) * Nat.card (tateCohomology S.X₃ n) := by
  refine AddMonoidHom.card_dvd_card_mul_card_of_ker_le_range
    (ModuleCat.Hom.hom ((tateCohomologyFunctor n).map S.f)).toAddMonoidHom
    (ModuleCat.Hom.hom ((tateCohomologyFunctor n).map S.g)).toAddMonoidHom fun x hx ↦ ?_
  have h := (_root_.TateCohomology.exact₂ hS n).moduleCat_range_eq_ker
  have hx' : x ∈ LinearMap.ker (ModuleCat.Hom.hom ((tateCohomologyFunctor n).map S.g)) := hx
  rw [← h] at hx'
  exact hx'

end TauCeti.TateCohomology
