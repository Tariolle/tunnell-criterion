/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- Proof-only: `QuotSMulTop` supplies the transport used to prove `length_quotient_lsmul_congr`;
-- no statement in this file mentions it.

public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.LocalRing.Length
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.LocalizedModule.Submodule
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.QuotSMulTop
public import Backport.Patch.Mathlib.GroupTheory.Subgroup.Simple
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Backport.Patch.Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
Mathlib defines `Module.length R M` as the Krull dimension of the lattice of submodules and
proves that it is additive in short exact sequences. This file adds the facts about it that a
length-counting argument needs but Mathlib does not yet have: monotonicity in the submodule
quotiented by, additivity along a filtration, the length of an image, the fact that finitely
generated submodules already see the whole length, the ascent of finite length along a scalar
tower, the length of `R ⧸ 𝔪` for a maximal ideal `𝔪`, the finite length of a quotient of a
noetherian ring by an ideal whose radical is maximal, and the infinite length of a ring of positive
Krull dimension over itself.

The finite-generation reduction is the load-bearing one. `Module.length` is a supremum over
strictly increasing chains, and any *finite* chain — in particular any one witnessing a finite
lower bound on the length — is realised inside a finitely generated submodule, spanned by one
element taken from each of its steps. So a uniform bound on finitely generated submodules is a
bound on the module.

Multiplication by a ring element `a` on a module `M` is written throughout as
`LinearMap.range (LinearMap.lsmul A M a)`, which is the submodule `aM`. Mathlib spells the same
submodule pointwise, as `a • ⊤`, and quotients by it in `QuotSMulTop`. `TauCeti.map_lsmul_eq_smul`
is the single bridge between the two readings: `TauCeti.range_lsmul_eq_smul_top` and hence
`TauCeti.length_quotient_lsmul_congr` are derived from it, so that Mathlib's `QuotSMulTop` API
applies to the quotients appearing here without any further appeal to defeq.

* `TauCeti.finrank_eq_length_mul_finrank_residueField`: for a local `k`-algebra `B`,
  `dim_k M = ℓ_B(M) · [κ(B) : k]`.

* `TauCeti.length_quotient_anti`: `M ⧸ Q` is no longer than `M ⧸ P` when `P ≤ Q`.
* `LinearMap.length_eq_length_ker_add_length_range`: rank-nullity for length.
* `LinearMap.length_quotient_range_eq_length_ker`: an endomorphism of a module of finite length
  has a cokernel and a kernel of the same length.
* `TauCeti.length_le_add_of_exact`: the middle term of an exact sequence `N ⟶ M ⟶ P` is no longer
  than `N` and `P` together.
* `TauCeti.length_add_length_add_length_eq_of_exact`: along an exact sequence
  `0 ⟶ A₀ ⟶ B₀ ⟶ C₀ ⟶ A₁ ⟶ B₁ ⟶ C₁ ⟶ 0`, `ℓ(A₀) + ℓ(C₀) + ℓ(B₁) = ℓ(B₀) + ℓ(A₁) + ℓ(C₁)`.
* `TauCeti.length_quotient_eq_length_map_add_length_quotient_sup`: additivity along a filtration.
* `TauCeti.length_map_mkQ`: the length of the image of `N` in `M ⧸ P`.
* `TauCeti.length_quotient_comap_subtype_mono`: `N ⧸ (N ⊓ P)` grows with `N`.
* `TauCeti.length_quotient_comap_subtype_top`: `⊤ ⧸ P` has the length of `M ⧸ P`.
* `TauCeti.length_range_le_length_quotient`: the range of `f` is no longer than `M ⧸ K` when
  `K ≤ ker f`.
* `TauCeti.length_quotient_eq_length_quotient_comap_subtype_add`: for `P ≤ N`, `M ⧸ P` is filtered
  by `N ⧸ P` and `M ⧸ N`.
* `TauCeti.length_quotient_comap_subtype_range_map`: an injective `φ` gives `φ(M) ⧸ φ(N) ≃ M ⧸ N`.
* `TauCeti.length_map_mkQ_eq_add_length_quotient`: for `S ≤ X`, the image of `X` in `M ⧸ P` is
  filtered by the image of `S` and by `X ⧸ (S + X ⊓ P)`.
* `TauCeti.length_map_mkQ_le_add_length_quotient`: the image of `X` in `M ⧸ P` is no longer than
  the image of `S` together with `X ⧸ (X ⊓ S)`.
* `TauCeti.length_map_mkQ_le_length_quotient`: for `Y ≤ P` and `S ≤ N`, the image of `S` in
  `M ⧸ P` is no longer than `N ⧸ (N ⊓ Y)`.
* `TauCeti.length_map_mkQ_add_one_le`: for `N ≤ N'`, the image of `P` in `M ⧸ N'` is shorter by
  at least one than its image in `M ⧸ N` as soon as `P ⊓ N'` is not contained in `N`.
* `TauCeti.length_quotient_sup_le`: enlarging `Z` to `Z'` in `N ⧸ (N₁ + Z)` costs at most
  `length (Z' ⧸ Z)`.
* `TauCeti.length_quotient_sup_le_of_ker_le`: a map `ρ` on `N` with kernel in `Z'` and image in
  `T'` bounds `N ⧸ (N₁ + Z')` by `T' ⧸ T` and `T ⧸ ρ(N₁)`.
* `TauCeti.length_le_of_forall_fg`: a bound on all finitely generated submodules bounds the
  length.
* `TauCeti.isFiniteLength_of_tower`: finite length over `R` gives finite length over any `A`
  acting compatibly.
* `TauCeti.length_add_length_eq_length_add_length_of_exact`: in a four-term exact sequence the
  terms in odd and in even positions have the same total length.
* `TauCeti.surjective_of_injective_of_length_eq` and
  `TauCeti.injective_of_surjective_of_length_eq`: an injective map between modules of the same
  finite length is surjective, and a surjective one is injective.
* `TauCeti.length_quotient_comap_subtype_map`: an injective `f` identifies `N ⧸ (N ⊓ P)` with
  `f(N) ⧸ (f(N) ⊓ f(P))`.
* `TauCeti.length_quotient_comap_subtype_eq_add`: for `P ≤ Q ≤ N`, `N ⧸ P` is filtered by `Q ⧸ P`
  and `N ⧸ Q`.
* `TauCeti.map_lsmul_eq_smul` and `TauCeti.range_lsmul_eq_smul_top`: `aN` and `aM` as Mathlib's
  pointwise `a • N` and `a • ⊤`.
* `TauCeti.comap_subtype_map_lsmul`: `aN` computed inside `N` agrees with `aN` computed in the
  ambient module.
* `TauCeti.length_quotient_lsmul_congr`: the length of `M ⧸ aM` is a linear-equivalence invariant.
* `TauCeti.length_quotient_smul_le`: multiplication by `c` maps `N ⧸ (N ⊓ U + N ⊓ Θ)` onto
  `cN ⧸ (cN ⊓ U + cN ⊓ Θ)`.
* `TauCeti.length_quotient_lsmul_le_of_forall_fg`: the finite-generation reduction for `M ⧸ aM`.
* `TauCeti.isFiniteLength_quotient_of_nonZeroDivisor_mem`: over a noetherian ring `A` of dimension
  at most one, `A ⧸ I` has finite length when `I` contains a non-zero-divisor.
* `TauCeti.isFiniteLength_of_nonZeroDivisor_mem_annihilator`: over a noetherian ring of dimension
  at most one, a finitely generated module killed by a non-zero-divisor has finite length; in
  particular a finitely generated torsion module does (`Module.IsTorsion.isFiniteLength`), such as
  the kernel of a localization at the non-zero-divisors (`IsLocalizedModule.isFiniteLength_ker`).
* `LinearMap.ker_mkQ_comp_codRestrict` and `LinearMap.length_quotient_sup_comap_ker`: for a
  linear map `e`, the kernel of the induced map `M → eM ⧸ a·eM`, and the length of the quotient
  of `M` by it.
* `TauCeti.length_residueField_eq_one`: the residue field of a local ring `A` has length one
  over `A`.
* `TauCeti.natCard_eq_pow_of_length_eq` and `TauCeti.natCard_eq_pow_length_toNat`: a module of
  finite length `ℓ` over a local ring whose residue field has `q` elements has `q ^ ℓ` elements;
  conversely, by `TauCeti.length_eq_iff_natCard_eq_pow`, it has length `n` iff it has `q ^ n`
  elements.
* `TauCeti.length_self_eq_top_of_ringKrullDim_pos`: a ring of positive Krull dimension has infinite
  length over itself.
* `Ideal.length_quotient_eq_one`: `length (A ⧸ 𝔪) = 1` for a maximal (left) ideal `𝔪` of a ring
  `A`, the quotient being a simple module.
* `Ideal.isFiniteLength_quotient_of_isMaximal_radical`: `A ⧸ I` has finite length when `A` is
  noetherian and the radical of `I` is maximal. It is in the namespace of `Ideal` rather than that
  of `TauCeti` because its first explicit argument is an ideal, so that a consumer reads it as
  `I.isFiniteLength_quotient_of_isMaximal_radical`.
* `Ideal.isFiniteLength_quotient_smul_top_of_isMaximal_radical`: `M ⧸ I M` has finite length for
  a finite module `M` over a noetherian ring when the radical of `I` is maximal.
* `Ideal.length_localizedModule_quotient_eq_one`: for a prime `𝔭`, the localization of `A ⧸ 𝔭`
  at `𝔭` has length one over `A_𝔭`, being its residue field.
* `MaximalSpectrum.length_quotient_eq_length_residueField` and
  `MaximalSpectrum.toNat_length_quotient_eq_finrank_residueField`: for `A` local and a maximal
  ideal `m` of an `A`-algebra `B`, the `A`-length of `B ⧸ m` is the residue degree
  `[κ(B_m) : κ(A)]`, for any chosen localization `B_m`.
* `Ideal.isFiniteLength_quotient_pow_of_fg`: `A ⧸ 𝔪 ⁿ` has finite length for every `n` when `𝔪` is
  a finitely generated maximal ideal, with no noetherian hypothesis.
* `TauCeti.isFiniteLength_quotient_maximalIdeal_pow`: `A ⧸ 𝔪 ⁿ` has finite length for every `n`
  over a noetherian local ring, so it is an Artinian ring
  (`TauCeti.isArtinianRing_quotient_maximalIdeal_pow`).
* `Submodule.eq_of_le_of_length_eq`: a submodule contained in another of the same finite length
  is equal to it.
* `Submodule.IsDetectedBy.length_le`: a module `Z` of functions `G → B` detected by a finite set
  `s` has length at most that of `Z` modulo its `C`-torsion plus `#s` times that of the
  `C`-torsion of `B`.
* `LinearMap.length_eq_of_bijective`: a bijective semilinear map along a surjective ring
  homomorphism preserves length.
* `Ideal.length_quotient_map_of_surjective`: along a surjective ring homomorphism `ψ : A → B`, the
  length of `B ⧸ ψ(I)` over `B` is the length of `A ⧸ (I + ker ψ)` over `A`.
* `LinearEquiv.length_localizedModule_comap`: for a ring isomorphism `σ : A → B` and a
  `σ`-semilinear equivalence `N ≃ M`, the localizations `N_{σ⁻¹ 𝔮}` and `M_𝔮` have the same length,
  for every prime `𝔮` of `B`.
-/

public section

namespace LinearMap

variable {A M N : Type*} [Ring A] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

end LinearMap

namespace TauCeti

section Ring

variable {A M : Type*} [Ring A] [AddCommGroup M] [Module A M]

/-- Quotienting by a larger submodule cannot increase length. -/
theorem length_quotient_anti {P Q : Submodule A M} (h : P ≤ Q) :
    Module.length A (M ⧸ Q) ≤ Module.length A (M ⧸ P) := by
  rw [Module.length_quotient, Module.length_quotient]
  exact Order.coheight_anti h

/-- **Filtration additivity.** The image of `N` in `M ⧸ P` and the further quotient
`M ⧸ (P ⊔ N)` account between them for the whole of `M ⧸ P`. -/
theorem length_quotient_eq_length_map_add_length_quotient_sup (N P : Submodule A M) :
    Module.length A (M ⧸ P) = Module.length A (N.map P.mkQ) + Module.length A (M ⧸ (P ⊔ N)) := by
  rw [← (Submodule.quotientQuotientEquivQuotientSup P N).length_eq]
  exact Module.length_eq_add_of_exact (N.map P.mkQ).subtype (N.map P.mkQ).mkQ
    (Submodule.subtype_injective _) (Submodule.mkQ_surjective _)
    (LinearMap.exact_subtype_mkQ _)

/-- The image of `N` in `M ⧸ P` has the length of `N ⧸ (N ⊓ P)`, for any `P`; in particular no
`P ≤ N` is needed. -/
theorem length_map_mkQ (N P : Submodule A M) :
    Module.length A (N.map P.mkQ) = Module.length A (↥N ⧸ Submodule.comap N.subtype P) := by
  have hker : LinearMap.ker (P.mkQ ∘ₗ N.subtype) = Submodule.comap N.subtype P := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have hran : LinearMap.range (P.mkQ ∘ₗ N.subtype) = N.map P.mkQ := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  rw [← hran, ← hker]
  exact ((LinearMap.quotKerEquivRange (P.mkQ ∘ₗ N.subtype)).length_eq).symm

/-- For submodules `P ≤ N`, the quotient `M ⧸ P` is filtered by `N ⧸ P` and `M ⧸ N`. -/
theorem length_quotient_eq_length_quotient_comap_subtype_add {P N : Submodule A M} (h : P ≤ N) :
    Module.length A (M ⧸ P) =
      Module.length A (↥N ⧸ P.comap N.subtype) + Module.length A (M ⧸ N) := by
  rw [length_quotient_eq_length_map_add_length_quotient_sup N P, length_map_mkQ, sup_eq_right.2 h]

/-- An injective linear map `φ` induces `φ(M) ⧸ φ(N) ≃ M ⧸ N`, so these have the same length. -/
theorem length_quotient_comap_subtype_range_map {M' : Type*} [AddCommGroup M'] [Module A M']
    {φ : M →ₗ[A] M'} (hφ : Function.Injective φ) (N : Submodule A M) :
    Module.length A (↥(LinearMap.range φ) ⧸ (N.map φ).comap (LinearMap.range φ).subtype) =
      Module.length A (M ⧸ N) := by
  refine (Submodule.Quotient.equiv N _ (LinearEquiv.ofInjective φ hφ) ?_).length_eq.symm
  ext ⟨x, hx⟩
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply,
    LinearEquiv.coe_coe, Subtype.ext_iff, LinearEquiv.ofInjective_apply]

/-- **Length is detected by finitely generated submodules.** -/
theorem length_le_of_forall_fg {c : ℕ∞} (h : ∀ N : Submodule A M, N.FG → Module.length A N ≤ c) :
    Module.length A M ≤ c := by
  rw [Module.length_eq_height, Order.height_le_iff]
  intro l _
  -- Pick a witness for each strict step of `l`, and span them: the chain survives inside that span.
  have hx : ∀ i : Fin l.length, ∃ x : M, x ∈ l i.succ ∧ x ∉ l i.castSucc := fun i =>
    SetLike.exists_of_lt (l.strictMono i.castSucc_lt_succ)
  choose x hx1 hx2 using hx
  set N : Submodule A M := Submodule.span A (Set.range x)
  have hxN : ∀ i, x i ∈ N := fun i => Submodule.subset_span ⟨i, rfl⟩
  have hmono : StrictMono (fun i => Submodule.comap N.subtype (l i)) :=
    Fin.strictMono_iff_lt_succ.mpr fun i => SetLike.lt_iff_le_and_exists.mpr
      ⟨Submodule.comap_mono (l.strictMono i.castSucc_lt_succ).le, ⟨x i, hxN i⟩, hx1 i, hx2 i⟩
  refine le_trans ?_ (h N (Submodule.fg_span (Set.finite_range x)))
  rw [Module.length_eq_height]
  exact Order.length_le_height (p := .mk l.length _ hmono) le_top

end Ring

section CommSemiring

open scoped Pointwise

variable {A M : Type*} [CommSemiring A] [AddCommMonoid M] [Module A M]

/-- `aN`, written as the image of the submodule `N` under multiplication by `a`, is the pointwise
scalar multiple `a • N`. This is the only bridge between the two readings of `aN`; the rest of
this file meets Mathlib's pointwise API through it. -/
theorem map_lsmul_eq_smul (N : Submodule A M) (a : A) :
    N.map (LinearMap.lsmul A M a) = a • N := by
  rw [Submodule.pointwise_smul_def]
  exact congrArg (fun f : M →ₗ[A] M => Submodule.map f N) (LinearMap.ext fun _ => rfl)

/-- `aM`, written as the range of multiplication by `a`, is the pointwise scalar multiple
`a • ⊤` that Mathlib's `QuotSMulTop` quotients by. -/
theorem range_lsmul_eq_smul_top (a : A) :
    LinearMap.range (LinearMap.lsmul A M a) = a • (⊤ : Submodule A M) := by
  rw [← map_lsmul_eq_smul, Submodule.map_top]

end CommSemiring

section CommRing

open scoped Pointwise

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]

/-- The length of `M ⧸ aM` depends on `M` only through its linear equivalence class.

This proves nothing that Mathlib does not: it is `QuotSMulTop.congr` read through
`range_lsmul_eq_smul_top`, and exists only so that the change of spelling is not repeated at each
call site. It is stated forward-only, because rewriting back out of a `QuotSMulTop`-shaped goal is
not type-correct — the `AddCommGroup` instance on the quotient depends on the submodule being
rewritten. -/
theorem length_quotient_lsmul_congr {N : Type*} [AddCommGroup N] [Module A N] (e : M ≃ₗ[A] N)
    (a : A) :
    Module.length A (M ⧸ LinearMap.range (LinearMap.lsmul A M a))
      = Module.length A (N ⧸ LinearMap.range (LinearMap.lsmul A N a)) := by
  rw [range_lsmul_eq_smul_top, range_lsmul_eq_smul_top]
  exact (QuotSMulTop.congr a e).length_eq

/-- **Reduction of the length of `M ⧸ aM` to finitely generated submodules.** -/
theorem length_quotient_lsmul_le_of_forall_fg {a : A} {c : ℕ∞} (h : ∀ N : Submodule A M, N.FG →
      Module.length A (↥N ⧸ LinearMap.range (LinearMap.lsmul A ↥N a)) ≤ c) :
    Module.length A (M ⧸ LinearMap.range (LinearMap.lsmul A M a)) ≤ c := by
  set P : Submodule A M := LinearMap.range (LinearMap.lsmul A M a)
  refine length_le_of_forall_fg fun Q hQ => ?_
  -- A finitely generated submodule of `M ⧸ aM` is the image of a finitely generated `N ≤ M`.
  obtain ⟨s, hs⟩ := hQ
  choose g hg using Submodule.mkQ_surjective P
  set N : Submodule A M := Submodule.span A (g '' (s : Set (M ⧸ P))) with hN
  have hNfg : N.FG := Submodule.fg_span (s.finite_toSet.image _)
  have hQeq : Q = N.map P.mkQ := by
    rw [hN, Submodule.map_span, ← hs, ← Set.image_comp]
    congr 1
    simp [hg]
  have hle : LinearMap.range (LinearMap.lsmul A ↥N a) ≤ Submodule.comap N.subtype P := by
    rintro y ⟨z, rfl⟩
    exact ⟨(z : M), rfl⟩
  calc Module.length A ↥Q = Module.length A ↥(N.map P.mkQ) := by rw [hQeq]
    _ = Module.length A (↥N ⧸ Submodule.comap N.subtype P) := length_map_mkQ N P
    _ ≤ Module.length A (↥N ⧸ LinearMap.range (LinearMap.lsmul A ↥N a)) :=
        length_quotient_anti hle
    _ ≤ c := h N hNfg

/-- In a Noetherian ring of Krull dimension at most one, the quotient by an ideal containing a
non-zero-divisor has finite length. -/
theorem isFiniteLength_quotient_of_nonZeroDivisor_mem [IsNoetherianRing A] [Ring.KrullDimLE 1 A]
    (I : Ideal A) {x : A} (hxI : x ∈ I) (hx : x ∈ nonZeroDivisors A) :
    IsFiniteLength A (A ⧸ I) := by
  have hle : Ideal.span {x} ≤ I := (Ideal.span_singleton_le_iff_mem I).mpr hxI
  exact (isFiniteLength_quotient_span_singleton A hx).of_surjective
    (f := Submodule.factor hle) (Submodule.factor_surjective hle)

end CommRing

section LocalRing

open _root_.IsLocalRing

variable {A : Type*} [CommRing A] [IsLocalRing A]

variable {M : Type*} [AddCommGroup M] [Module A M]

end LocalRing

end TauCeti

namespace Ideal

section Ring

variable {A : Type*} [Ring A]

end Ring

section CommRing

variable {A : Type*} [CommRing A]

end CommRing

section NoetherianRing

variable {A : Type*} [CommRing A] [IsNoetherianRing A]

end NoetherianRing

section NoetherianLocalRing

open _root_.IsLocalRing

variable {A : Type*} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]

end NoetherianLocalRing

section Localization

variable {A : Type*} [CommRing A]

end Localization

end Ideal

namespace TauCeti

section PositiveKrullDimension

variable {A : Type*} [CommRing A]

end PositiveKrullDimension

end TauCeti

namespace Submodule

variable {A M : Type*} [Ring A] [AddCommGroup M] [Module A M]

section IsDetectedBy

variable {O G B : Type*} [CommRing O] [AddCommGroup B] [Module O B]

end IsDetectedBy

end Submodule

namespace LinearMap

variable {R S M N : Type*} [Ring R] [Ring S] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module S N] {σ : R →+* S} [RingHomSurjective σ]

end LinearMap

namespace LinearMap

section CommRing

open scoped Pointwise

variable {A V W : Type*} [CommRing A] [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W]

/-- The kernel of the map `M → eM ⧸ a·eM` induced by a linear map `e` is
`aM ⊔ (M ⊓ ker e)`. -/
theorem ker_mkQ_comp_codRestrict (e : V →ₗ[A] W) (M : Submodule A V) (a : A) :
    LinearMap.ker ((LinearMap.range (LinearMap.lsmul A ↥(M.map e) a)).mkQ ∘ₗ
        LinearMap.codRestrict (M.map e) (e ∘ₗ M.subtype) (fun y => Submodule.mem_map_of_mem
            y.property))
      = LinearMap.range (LinearMap.lsmul A ↥M a) ⊔ Submodule.comap M.subtype (LinearMap.ker e) := by
  set g : ↥M →ₗ[A] ↥(M.map e) :=
    LinearMap.codRestrict (M.map e) (e ∘ₗ M.subtype) (fun y => Submodule.mem_map_of_mem y.property)
  have hg : Function.Surjective g := LinearMap.submoduleMap_surjective e M
  have hmap : LinearMap.range (LinearMap.lsmul A ↥(M.map e) a) =
      (LinearMap.range (LinearMap.lsmul A ↥M a)).map g := by
    rw [TauCeti.range_lsmul_eq_smul_top, TauCeti.range_lsmul_eq_smul_top,
      Submodule.map_pointwise_smul, Submodule.map_top, LinearMap.range_eq_top.mpr hg]
  rw [LinearMap.ker_comp, Submodule.ker_mkQ, hmap, Submodule.comap_map_eq,
    LinearMap.ker_codRestrict, LinearMap.ker_comp]

/-- **The length of the quotient by the kernel of the projected map.** For `e : V → W`, the
quotient of `M` by `aM ⊔ (M ⊓ ker e)` has the length of `e M ⧸ a·e M`. -/
theorem length_quotient_sup_comap_ker (e : V →ₗ[A] W) (M : Submodule A V) (a : A) :
    Module.length A (↥M ⧸ (LinearMap.range (LinearMap.lsmul A ↥M a) ⊔
        Submodule.comap M.subtype (LinearMap.ker e))) =
      Module.length A (↥(M.map e) ⧸ LinearMap.range (LinearMap.lsmul A ↥(M.map e) a)) := by
  set g : ↥M →ₗ[A] ↥(M.map e) :=
    LinearMap.codRestrict (M.map e) (e ∘ₗ M.subtype) (fun y => Submodule.mem_map_of_mem y.property)
  set Q : Submodule A ↥(M.map e) := LinearMap.range (LinearMap.lsmul A ↥(M.map e) a)
  have hgsurj : Function.Surjective g := LinearMap.submoduleMap_surjective e M
  have hker : LinearMap.ker (Q.mkQ ∘ₗ g) = LinearMap.range (LinearMap.lsmul A ↥M a) ⊔
      Submodule.comap M.subtype (LinearMap.ker e) := e.ker_mkQ_comp_codRestrict M a
  rw [← hker]
  exact (LinearMap.quotKerEquivOfSurjective (Q.mkQ ∘ₗ g)
    ((Submodule.mkQ_surjective Q).comp hgsurj)).length_eq

end CommRing

end LinearMap

namespace LinearEquiv

variable {A B N M : Type*} [CommRing A] [CommRing B] [AddCommGroup N] [Module A N]
  [AddCommGroup M] [Module B M] {σ : A →+* B} {σ' : B →+* A} [RingHomInvPair σ σ']
  [RingHomInvPair σ' σ]

end LinearEquiv

namespace Ideal

end Ideal

namespace TauCeti

end TauCeti
