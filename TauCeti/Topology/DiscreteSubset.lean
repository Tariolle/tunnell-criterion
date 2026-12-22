/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Topology.Separation.Hausdorff
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
If the trace `U ∩ S` of `S` on `U` is discrete, every point `x ∈ U ∩ S` is isolated in `U ∩ S`, so
`U \ S` belongs to the relative punctured neighbourhood filter `𝓝[U \ {x}] x`
(`IsDiscrete.sdiff_mem_nhdsWithin`). When `U` is open, `𝓝[U \ {x}] x = 𝓝[≠] x`, giving the ambient
punctured neighbourhood membership `U \ S ∈ 𝓝[≠] x` (`IsOpen.sdiff_mem_nhdsNE_of_isDiscrete`).

A point `x` of a T1 space is isolated as soon as some function `f` into a Hausdorff space, tending
to `y` along the cofinite filter, is continuous at `x` with `f x ≠ y`
(`Filter.Tendsto.isOpen_singleton_of_cofinite`): near `x` the values of `f` stay away from `y`,
which happens only finitely often. For instance, a summable real-valued function that is continuous
at `x` and nonzero there is one such `f`, with `y = 0`.

On a connected compact space, a dependent function `s` which is not identically zero, and which near
every point either vanishes identically or has no zero other than that point, has finitely many
zeros (`TauCeti.finite_setOf_eq_zero_of_forall_eventually`): the set of points near which `s`
vanishes is open and closed, hence empty, so the nonzero set of `s` is codiscrete, and a codiscrete
subset of a compact space is cofinite.

In a T1 space, a set is closed and discrete exactly when it meets some neighbourhood of each point
in a finite set (`TauCeti.isClosed_and_isDiscrete_iff_forall_finite_inter`).

* `IsDiscrete.sdiff_mem_nhdsWithin`: `U \ S ∈ 𝓝[U \ {x}] x` whenever `U ∩ S` is discrete and
  `x ∈ U ∩ S`.
* `IsOpen.sdiff_mem_nhdsNE_of_isDiscrete`: `U \ S ∈ 𝓝[≠] x` whenever `U` is open, `U ∩ S` is
  discrete, and `x ∈ U ∩ S`.
* `Filter.Tendsto.isOpen_singleton_of_cofinite`: in a T1 space, `{x}` is open if some `f` into a
  Hausdorff space with `f → y` along the cofinite filter is continuous at `x` with `f x ≠ y`.
* `TauCeti.finite_setOf_eq_zero_of_forall_eventually`: on a connected compact space, a function
  which is not identically zero, and near each point vanishes identically or has no other zero, has
  finitely many zeros.
* `TauCeti.isClosed_and_isDiscrete_iff_forall_finite_inter`: in a T1 space, a set is closed and
  discrete exactly when it meets some neighbourhood of each point in a finite set.
-/

public section

open Filter Set Topology

/-- A point `x` of a T1 space is isolated if some function `f` into a Hausdorff space tends to `y`
along the cofinite filter and is continuous at `x` with `f x ≠ y`: a neighbourhood of `x` on which
`f` stays away from `y` is finite. For instance, `f` can be a summable real-valued function that
is continuous at `x` and nonzero there, with `y = 0`. -/
theorem Filter.Tendsto.isOpen_singleton_of_cofinite {X Y : Type*} [TopologicalSpace X] [T1Space X]
    [TopologicalSpace Y] [T2Space Y] {f : X → Y} {y : Y} (hf : Tendsto f cofinite (𝓝 y)) {x : X}
    (hx : ContinuousAt f x) (hne : f x ≠ y) : IsOpen ({x} : Set X) := by
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hne
  exact isOpen_singleton_of_finite_mem_nhds x (hx.preimage_mem_nhds (hU.mem_nhds hxU))
    ((mem_cofinite.1 (hf (hV.mem_nhds hyV))).subset fun _ hz ↦ Set.disjoint_left.1 hUV hz)

namespace TauCeti

end TauCeti
