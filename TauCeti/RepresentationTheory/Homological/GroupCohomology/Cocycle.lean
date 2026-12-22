/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Coinvariants
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import Backport.Patch.Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree


/-!
Facts about cocycles in the sense of Mathlib's unbundled `groupCohomology.IsCocycle₁`,
`groupCohomology.IsCocycle₂` and `groupCohomology.IsMulCocycle₁`, which need no topology and no
representation:

* `groupCohomology.smul_apply_inv_mul_mul_of_isCocycle₁`: conjugating the argument by `k` and
  then acting by `k` adds `m • f k - f k` to the value at `m`, for any scalar multiplication of
  `G` on `M`: `k • f (k⁻¹ * m * k) = m • f k - f k + f m`.
* `groupCohomology.IsCocycle₁.apply_commutatorElement_of_apply_eq_zero`: the value at `⁅g, z⁆`
  for a `1`-cocycle vanishing at `z`.
* `groupCohomology.smul_zero_of_isCocycle₁`: an action admitting a `1`-cocycle fixes `0`.
* `groupCohomology.IsMulCocycle₁.pow`: pointwise powers of multiplicative `1`-cocycles are
  multiplicative `1`-cocycles.
* `groupCohomology.IsCocycle₁.add` and `groupCohomology.IsCoboundary₁.isCocycle₁`: `1`-cocycles
  are closed under addition, and `1`-coboundaries are `1`-cocycles, for a distributive action.
* `groupCohomology.zeroLocus`: the zero locus `{g | f g = 0}` is a subgroup of `G`, for any group
  action (not necessarily distributive) admitting the cocycle. As a set it is `f ⁻¹' {0}`
  (`groupCohomology.coe_zeroLocus`). `GroupCohomology/Cocycle/Topology.lean` shows it is closed
  when `f` is continuous into a `T1` space, and deduces that such an `f` vanishing on a
  topological generating set vanishes everywhere.
* `groupCohomology.IsCocycle₁.conj`: for a `G`-module `M`, a `1`-cocycle `c` on a subgroup `H`
  conjugates to the `1`-cocycle `x ↦ g • c (g⁻¹ * x * g)` on `g H g⁻¹`, and its zero locus is
  conjugated by `g` (`groupCohomology.map_subtype_zeroLocus_conj`).

* `TauCeti.isCocycle₁_ext_of_forall_mem_zpowers`: a one-cocycle on a cyclic group is
  determined by its value at a generator.
* `TauCeti.isCocycle₂_ext_of_forall_mem_zpowers`: a two-cocycle on a cyclic group is
  determined by its values with the generator as second argument.
* `TauCeti.sum_smul_apply_eq_zero_of_isCocycle₁`: on a finite group, the group norm kills
  every value of a one-cocycle.
* `TauCeti.apply_mem_span_range_of_cocycle`: if `z (g * h) = z g + σ g (z h)` for `O`-linear
  endomorphisms `σ g`, each `σ g` sends the span of the values of `z` into itself.

For the bundled one-cocycles `groupCohomology.cocycles₁ A` of a representation `A`:

* `groupCohomology.cocycles₁_map_mul` and `groupCohomology.cocycles₁_apply_inv`: the cocycle
  identity `f (g * h) = ρ g (f h) + f g` and the inverse formula `f g⁻¹ = -ρ g⁻¹ (f g)`.
* `groupCohomology.cocycles₁_ext_of_closure_eq_top`: a one-cocycle is determined by its values
  on a generating set; `groupCohomology.cocycles₁_list_prod_eq_zero`: it vanishes on a product of
  elements at which it vanishes. Hence `Z¹(G, A)` is a finite module when `G` is finitely
  generated and `A` is a finite module over a Noetherian ring (an instance).
* `groupCohomology.cocycles₁_apply_inv_mul_inv_mul_mul`: the value of a one-cocycle at a
  commutator `a⁻¹ b⁻¹ a b`, given by the Fox derivatives of the commutator.
* `groupCohomology.cocycles₁_apply_mem_coinvariantsKer_of_mem_commutator`: modulo the coinvariant
  kernel a one-cocycle is a homomorphism, so it takes values in the coinvariant kernel on the
  commutator subgroup.
* `groupCohomology.exists_forall_apply_smul_eq_iff`: for a `G`-set `X`, a one-cocycle is the
  defect `F (g • x) - ρ g (F x)` of a function `F : X → A` iff it is a coboundary on every
  stabiliser. This is the cusp term of the boundary exact sequence of modular symbols.

Continuous cohomology uses the conjugation identity in the five-term sequence and in
transgression, and the cyclic-group facts in its first and second cohomology computations.
-/

public section

universe u w

namespace groupCohomology

open scoped commutatorElement

/-- Conjugating the argument of a `1`-cocycle by `k` and then acting by `k` adds `m • c k - c k`
to its value at `m`: `k • c (k⁻¹ * m * k) = m • c k - c k + c m`. Only a scalar multiplication
of `G` on `M` is needed, not an action. -/
theorem smul_apply_inv_mul_mul_of_isCocycle₁ {G M : Type*} [Group G] [AddCommGroup M] [SMul G M]
    {c : G → M} (hc : IsCocycle₁ c) (k m : G) :
    k • c (k⁻¹ * m * k) = m • c k - c k + c m := by
  have hmul : k * (k⁻¹ * m * k) = m * k := by group
  have h := hc k (k⁻¹ * m * k)
  rw [hmul, hc m k] at h
  rw [eq_sub_of_add_eq h.symm]
  abel

variable {G M : Type*} [Group G] [AddCommGroup M] [MulAction G M]

section Conj

open scoped Pointwise

variable {G M : Type*} [Group G] [AddCommGroup M] [DistribMulAction G M] {H : Subgroup G}

end Conj

/-! ### One-cocycles of a representation -/

section Rep

variable {k G : Type u} [CommRing k] [Group G] {A : Rep.{w} k G}

end Rep

end groupCohomology

namespace TauCeti

section Span

variable {G O M : Type*} [Mul G] [Ring O] [AddCommGroup M] [Module O M]

end Span

open groupCohomology

variable {G M : Type*} [Group G] [AddCommGroup M] [MulAction G M]

end TauCeti
