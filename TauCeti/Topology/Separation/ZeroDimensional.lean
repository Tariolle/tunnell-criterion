/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.Basic
public import Backport.Mathlib.Topology.InductiveDimension.Classes
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Piecewise
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
Let `X` be a zero-dimensional space — one with a basis of clopen sets, such as a profinite space —
and let `Y` be a discrete space. This file proves that a continuous map into `Y` defined on a
*compact* subset `s ⊆ X` extends to a continuous map on all of `X`, as soon as one of `s` and `Y`
is nonempty; equivalently, that restriction `C(X, Y) → C(s, Y)` is surjective for every compact
`s ⊆ X` when `Y` is nonempty.

This is the zero-dimensional analogue of the Tietze extension theorem. Nothing can be averaged
here, since `Y` is a bare discrete space; instead each point of `s` has a clopen neighbourhood on
whose trace on `s` the map is constant, finitely many of these cover `s` by compactness, and the
extension is glued from the constant values on these clopens.

* `TauCeti.exists_continuous_eqOn_range_subset_image`: for a nonempty compact `s`, a map
  continuous on `s` extends to a continuous map on `X` whose range is still contained in the
  image of `s`.
* `TauCeti.exists_continuous_eqOn`: an ambient function continuous on an arbitrary compact `s`
  agrees there with a continuous function on `X`, without a nonemptiness assumption.
* `ContinuousMap.exists_restrict_eq_of_discrete` and
  `ContinuousMap.restrict_surjective_of_discrete`: the bundled form, for a compact set.
* `ContinuousMap.exists_extension_of_discrete`: the bundled form, for an embedding of a compact
  space.

The statements come both for a bare function together with `ContinuousOn` and for bundled
`ContinuousMap`s. The unbundled form is the one continuous cochains are written in, and the bundled
form mirrors Mathlib's Tietze API; it lives in the root `ContinuousMap` namespace, so that dot
notation on a `C(s, Y)` reaches it, and carries an `_of_discrete` suffix to distinguish it from
Mathlib's `TietzeExtension` form of the same statement.

The bundled forms need a nonemptiness hypothesis. If `s` is empty and `Y` is empty while `X` is not,
there is a continuous map on `s` and none on `X`, so one of `s` and `Y` has to be assumed nonempty.
In the unbundled form, the ambient function `f : X → Y` already rules out this obstruction.

Zero-dimensionality of `X` is not decoration either. On the compact Hausdorff space
`[0, 1] ⊆ ℝ` no map into a discrete space separates the two points of the compact subset
`{0, 1}`, so a map taking two distinct values there has no continuous extension; this is spelled
out as an example in `TauCeti/Topology/LocallyConstant/Preconnected.lean`, where the
preconnectedness that drives it lives. Compactness of `s` is what makes finitely many clopens
suffice, and discreteness of `Y` is what makes the map locally constant on `s`.
-/

public section

open Set Topology

namespace TauCeti

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable [ZeroDimensionalSpace X] [DiscreteTopology Y] {s : Set X}

end TauCeti

/-! ### The bundled form

These live in the root `ContinuousMap` namespace, next to Mathlib's Tietze extension theorems and
within reach of dot notation on a `C(s, Y)`. -/

namespace ContinuousMap

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable [ZeroDimensionalSpace X] [DiscreteTopology Y] {s : Set X}

end ContinuousMap
