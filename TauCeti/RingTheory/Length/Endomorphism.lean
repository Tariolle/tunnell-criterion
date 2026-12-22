/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.RingTheory.Length
import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.OrderOfVanishing.Basic
public import Backport.Patch.Mathlib.GroupTheory.Subgroup.Simple
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Backport.Patch.Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
For an injective endomorphism `φ` of an `A`-module `M`, the length of its cokernel `M ⧸ φ(M)` is
the invariant `e_A(φ, M)` of Fulton, *Intersection Theory*, Appendix A.2, in the case where the
kernel vanishes. This file records the two properties of it on which the comparison of orders of
vanishing with norms rests, subadditivity bounds for endomorphisms that need not be injective, and
bounds on the colength of submodules containing `aM`. The two properties are:

* `TauCeti.length_quotient_range_comp`: it is additive under composition,
  `e(φ ∘ ψ) = e(φ) + e(ψ)`;
* `TauCeti.length_quotient_range_restrict`: it does not change when `M` is replaced by a submodule
  `N` with `φ(N) ⊆ N` and `M ⧸ N` of finite length.

These two properties are read off the length of a quotient of `M` along two filtrations. An
injective `φ` maps `M` isomorphically onto `φ(M)`, carrying any submodule `N` to `φ(N)`, so that
`φ(M) ⧸ φ(N) ≃ M ⧸ N` (`TauCeti.length_quotient_comap_subtype_range_map`).

For endomorphisms that need not be injective, the cokernel length is subadditive:
`length (M ⧸ φψ(M)) ≤ length (M ⧸ φ(M)) + length (M ⧸ ψ(M))`
(`TauCeti.length_quotient_range_comp_le`), hence at most the sum over the factors of a product
(`TauCeti.length_quotient_range_list_prod_le`) and `m` times that of `φ` for `φ ^ m`
(`TauCeti.length_quotient_range_pow_le`). The same holds inside a submodule `N`, with the colength
of `N ⊓ φ(N)` in `N` in place of the cokernel and no hypothesis `φ(N) ⊆ N`
(`TauCeti.length_quotient_comap_subtype_map_comp_le`,
`TauCeti.length_quotient_comap_subtype_map_list_prod_le`,
`TauCeti.length_quotient_comap_subtype_map_pow_le`). The cokernel forms are the case `N = ⊤` of
the submodule forms.

For a non-zero-divisor `a` and an ideal `I` with `A ⧸ I` of finite length,
`TauCeti.length_quotient_range_restrict` gives `length (I ⧸ aI) = ord_A a`
(`TauCeti.length_quotient_lsmul_ideal_eq_ord`). For the scalar endomorphisms of a finitely
generated torsion-free module `M` over a Noetherian domain of dimension at most one,
`length (M ⧸ aM) = rank M * ord_A a`
(`TauCeti.length_quotient_lsmul_eq_finrank_mul_ord`). The proof replaces `M` by a free submodule
of full rank with torsion quotient (`TauCeti.exists_linearIndependent_smul_mem_span`, a
repackaging of Mathlib's `exists_linearIndepOn_smul_mem_span`), on which the cokernel is
`(A ⧸ aA)^rank`.
Consequently `length (M ⧸ T) ≤ rank M * ord_A a` for a submodule `T ⊇ aM`
(`TauCeti.length_quotient_le_finrank_mul_ord`), which over a principal ideal domain with an
irreducible `ϖ` reads `length (M ⧸ T) ≤ e * rank M` for `T ⊇ ϖ ^ e M`
(`TauCeti.length_quotient_le_mul_finrank`).

An endomorphism `f` whose kernel need not vanish is compared with the endomorphism `g` it induces
on a quotient `L` of `M` by a submodule of finite length: when `g` is injective,
`length (M ⧸ f(M)) = length (ker f) + length (L ⧸ g(L))`
(`TauCeti.length_quotient_range_eq_length_ker_add_of_comp_eq`). This is the snake lemma for the
action of `f` on `0 → ker(M → L) → M → L → 0`, together with the equality of the lengths of the
kernel and cokernel of an endomorphism of a module of finite length.

For a module with a finite basis, the cokernel of an endomorphism is the cokernel of its matrix
(`Module.Basis.length_quotient_range_eq_length_quotient_range_toMatrix`).
-/

public section

namespace TauCeti

variable {A M : Type*} [Ring A] [AddCommGroup M] [Module A M]

/-- **Cokernel length is insensitive to finite-length enlargement.** Let `φ` be an injective
endomorphism of `M` and `N` a submodule with `φ(N) ⊆ N` and `M ⧸ N` of finite length. Then the
cokernels of `φ` on `N` and on `M` have the same length. -/
theorem length_quotient_range_restrict {φ : M →ₗ[A] M} (hφ : Function.Injective φ)
    {N : Submodule A M} (h : ∀ x ∈ N, φ x ∈ N) (hN : IsFiniteLength A (M ⧸ N)) :
    Module.length A (↥N ⧸ LinearMap.range (φ.restrict h)) =
      Module.length A (M ⧸ LinearMap.range φ) := by
  -- `M ⧸ φ(N)` is filtered both by `N ⧸ φ(N)` and `M ⧸ N`, and by `φ(M) ⧸ φ(N) ≃ M ⧸ N` and
  -- `M ⧸ φ(M)`; the common finite term `length (M ⧸ N)` cancels.
  have hle : N.map φ ≤ N := Submodule.map_le_iff_le_comap.2 h
  have hr : LinearMap.range (φ.restrict h) = (N.map φ).comap N.subtype := by
    rw [LinearMap.range_eq_map, LinearMap.map_restrict, Submodule.map_subtype_top]
  have h₁ := length_quotient_eq_length_quotient_comap_subtype_add hle
  rw [length_quotient_eq_length_quotient_comap_subtype_add (LinearMap.map_le_range (f := φ)),
    length_quotient_comap_subtype_range_map hφ, ← hr] at h₁
  have hfin : Module.length A (M ⧸ N) ≠ ⊤ := Module.length_ne_top_iff.2 hN
  exact (WithTop.add_right_cancel hfin ((add_comm _ _).trans h₁)).symm

section Scalar

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]

/-- **The length of `I ⧸ aI` for an ideal `I`.** For an ideal `I` with `A ⧸ I` of finite length
and a non-zero-divisor `a`, `length (I ⧸ aI)` is the order of vanishing `Ring.ord A a`, which is
by definition `length (A ⧸ aA)`: the cokernel of multiplication by `a` does not change when `A` is
replaced by `I` (`TauCeti.length_quotient_range_restrict`). -/
theorem length_quotient_lsmul_ideal_eq_ord (I : Ideal A) (hI : IsFiniteLength A (A ⧸ I)) (a : A)
    (ha : a ∈ nonZeroDivisors A) :
    Module.length A (↥I ⧸ LinearMap.range (LinearMap.lsmul A ↥I a)) = Ring.ord A a := by
  have hinj : Function.Injective (LinearMap.lsmul A A a) := fun x y h ↦
    (isRegular_iff_mem_nonZeroDivisors.mpr ha).left (by simpa using h)
  have hI' : ∀ x ∈ I, LinearMap.lsmul A A a x ∈ I := fun x hx ↦ I.smul_mem a hx
  have hres : (LinearMap.lsmul A A a).restrict hI' = LinearMap.lsmul A I a := by
    ext; simp
  have hspan : LinearMap.range (LinearMap.lsmul A A a) = Ideal.span {a} := by
    ext x
    simp [Ideal.mem_span_singleton', mul_comm a]
  rw [← hres, length_quotient_range_restrict hinj hI' hI, hspan, Ring.ord]

variable [IsDomain A] [Module.IsTorsionFree A M]

end Scalar

end TauCeti
