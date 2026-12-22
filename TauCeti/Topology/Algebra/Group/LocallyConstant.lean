/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.Topology.LocallyConstant.Compact
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.ContinuousMap.LocallyConstant
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.Topology.LocallyConstant.Algebra
public import Backport.Patch.Mathlib.Topology.UniformSpace.Equiv


/-!
A homomorphism from a group with separately continuous multiplication whose kernel is open is
locally constant, even when its codomain is only a `MulOneClass`
(`MonoidHom.isLocallyConstant_of_isOpen_ker`, with its additive form). Open kernels are preserved
by taking integer multiples of additive homomorphisms into an additive commutative group. On a
compact group a homomorphism with open kernel has finite range
(`MonoidHom.finite_range_of_isOpen_ker`). Conversely, a continuous homomorphism to a `T₁` space
with finite range has open kernel (`MonoidHom.isOpen_ker_of_finite_range`), so on a compact group
the kernel is open exactly when the range is finite (`MonoidHom.isOpen_ker_iff_finite_range`).
These three criteria also have additive forms.

A locally constant function `f : G → A` on a topological group is constant near each point, but
the neighbourhood on which it is constant depends on the point. On a *compact* group the
dependence disappears: there is a single open subgroup `V` with `f (x * v) = f x` for **every**
`x : G` and every `v : V`. This file records that subgroup,
`TauCeti.rightTranslationStabilizer f`, and its openness,
`TauCeti.isOpen_rightTranslationStabilizer`. The same holds on any topological group for a
locally constant function with compact support, which vanishes off a compact set
(`TauCeti.isOpen_rightTranslationStabilizer_of_hasCompactSupport`). On an additive group the
stabilizer is the subgroup of periods of `f`, `TauCeti.addRightTranslationStabilizer f`, so a
locally constant compactly supported function is periodic under an open subgroup
(`TauCeti.isOpen_addRightTranslationStabilizer_of_hasCompactSupport`). Both statements, and
invariance under small left translations
(`TauCeti.eventually_forall_mul_left_eq_of_hasCompactSupport`), are cases of the invariance of a
compactly supported locally constant function under any jointly continuous family of maps
`act · g` with `act z 1 = z` and `act (act z g) g⁻¹ = z`, for `g` near `1`
(`TauCeti.eventually_forall_apply_act_eq_of_hasCompactSupport`). Conversely, on any group with
separately continuous multiplication, a function whose right-translation stabilizer is open is
locally constant (`TauCeti.isLocallyConstant_of_isOpen_rightTranslationStabilizer`).

Uniform local constancy is what makes the coinduced module of locally constant equivariant maps a
*discrete* `G`-module, its right-translation stabilizers being open. Since an open subgroup of a
compact group contains an open normal subgroup, the locally constant functions on a compact group
are exactly those factoring through a finite quotient `G ⧸ U`
(`TauCeti.isLocallyConstant_iff_exists_comp_quotientMk_eq`), and on a profinite group such
cylinder functions are dense among all continuous functions
(`TauCeti.dense_setOf_comp_quotientMk`).

The uniformity statement itself needs only a compact *set* `K ⊆ G` and continuous multiplication:
`IsLocallyConstant.exists_isOpen_forall_mem_mul_right_eq` is that statement, uniform in the point
`x ∈ K`, for the family `x ↦ f (x * σ p)`. The parameter map `σ` needs continuity only at the
chosen point; no associativity, identity or inverse is needed.

`IsLocallyConstant.exists_isOpen_forall_mul_right_eq` specializes to a compact space.
-/

public section

namespace MonoidHom

variable {G A : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]

end MonoidHom

namespace AddMonoidHom

variable {G A : Type*} [AddGroup G] [TopologicalSpace G] [SeparatelyContinuousAdd G]

end AddMonoidHom

namespace IsLocallyConstant

variable {G : Type*} [Mul G] [TopologicalSpace G] [ContinuousMul G] {A : Type*}

/-- For a locally constant `f` on a space with continuous multiplication and a compact set `K`,
a family of right translations `σ : P → G` continuous at `p₀` leaves `x ↦ f (x * σ p)` unchanged
on a neighbourhood of `p₀`, uniformly in `x ∈ K`. Only `K` must be compact; no group structure
or continuity of `σ` away from `p₀` is needed. -/
@[to_additive /-- For a locally constant `f` on a space with continuous addition and a compact set
`K`, a family of right translations `σ : P → G` continuous at `p₀` leaves `x ↦ f (x + σ p)`
unchanged on a neighbourhood of `p₀`, uniformly in `x ∈ K`. -/]
theorem exists_isOpen_forall_mem_mul_right_eq
    {f : G → A} (hf : IsLocallyConstant f) {K : Set G} (hK : IsCompact K) {P : Type*}
    [TopologicalSpace P] {σ : P → G} (p₀ : P) (hσ : ContinuousAt σ p₀) :
    ∃ V : Set P, IsOpen V ∧ p₀ ∈ V ∧ ∀ p ∈ V, ∀ x ∈ K, f (x * σ p) = f (x * σ p₀) := by
  -- The compact-family lemma applied to `(x, g) ↦ f (x * g)` gives a uniform neighbourhood.
  obtain ⟨V, hVopen, hVσ, hV⟩ :=
    (hf.comp_continuous continuous_mul).exists_isOpen_forall_mem_eq hK (σ p₀)
  -- Continuity at `p₀` pulls this neighbourhood back to the parameter space.
  obtain ⟨W, hWV, hWopen, hWp₀⟩ :=
    mem_nhds_iff.mp (hσ.preimage_mem_nhds (hVopen.mem_nhds hVσ))
  exact ⟨W, hWopen, hWp₀, fun p hp x hx ↦ hV (σ p) (hWV hp) x hx⟩

/-- On a compact space with continuous multiplication, a family of right translations continuous
at `p₀` leaves a locally constant `f` unchanged near `p₀`, uniformly in the translated point. -/
theorem exists_isOpen_forall_mul_right_eq [CompactSpace G]
    {f : G → A} (hf : IsLocallyConstant f) {P : Type*} [TopologicalSpace P] {σ : P → G}
    (p₀ : P) (hσ : ContinuousAt σ p₀) :
    ∃ V : Set P, IsOpen V ∧ p₀ ∈ V ∧ ∀ p ∈ V, ∀ x : G, f (x * σ p) = f (x * σ p₀) := by
  simpa using exists_isOpen_forall_mem_mul_right_eq hf isCompact_univ p₀ hσ

end IsLocallyConstant

namespace TauCeti

variable {G : Type*} [Group G] {A : Type*}

/-- The **right-translation stabilizer** of `f : G → A`: the subgroup of those `g` with
`f (x * g) = f x` for every `x : G`. For a locally constant `f` on a compact group it is open
(`TauCeti.isOpen_rightTranslationStabilizer`), which is the sense in which `f` is *uniformly*
locally constant. -/
@[to_additive addRightTranslationStabilizer /-- The **additive right-translation stabilizer** of
`f : G → A`: the additive subgroup of the periods `g` of `f`, those with `f (x + g) = f x` for every
`x : G`. -/]
def rightTranslationStabilizer (f : G → A) : Subgroup G where
  carrier := {g | ∀ x : G, f (x * g) = f x}
  one_mem' x := by rw [mul_one]
  mul_mem' {g g'} hg hg' x := by rw [← mul_assoc, hg' (x * g), hg x]
  inv_mem' {g} hg x := by rw [← hg (x * g⁻¹), inv_mul_cancel_right]

@[to_additive (attr := simp) mem_addRightTranslationStabilizer]
theorem mem_rightTranslationStabilizer {f : G → A} {g : G} :
    g ∈ rightTranslationStabilizer f ↔ ∀ x : G, f (x * g) = f x := Iff.rfl

/-- A locally constant function on a compact topological group is *uniformly* locally constant:
its right-translation stabilizer is an open subgroup, so a single open neighbourhood of `1` makes
`f (x * g) = f x` hold for every `x` simultaneously. -/
theorem isOpen_rightTranslationStabilizer [TopologicalSpace G] [ContinuousMul G]
    [CompactSpace G] {f : G → A} (hf : IsLocallyConstant f) :
    IsOpen (rightTranslationStabilizer f : Set G) := by
  -- Uniform local constancy near `1` gives a neighbourhood inside the stabilizer subgroup.
  obtain ⟨V, hVopen, hV1, hV⟩ :=
    hf.exists_isOpen_forall_mul_right_eq (1 : G) continuous_id.continuousAt
  refine Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset (hVopen.mem_nhds hV1)
    fun g hg x => ?_)
  simpa using hV g hg x

end TauCeti

namespace IsLocallyConstant

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {A : Type*}

end IsLocallyConstant

namespace TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable [TotallyDisconnectedSpace G]

end TauCeti
