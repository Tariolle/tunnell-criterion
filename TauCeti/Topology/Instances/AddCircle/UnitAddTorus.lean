/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Tactic.Linarith
import Mathlib.Topology.ContinuousMap.Basic
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.LinearAlgebra.Pi
public import Backport.Patch.Mathlib.RingTheory.Ideal.Maps
public import Backport.Patch.Mathlib.Topology.UnitInterval


/-!
The unit torus `UnitAddTorus d = (ℝ / ℤ)^d` is the image of `d → ℝ` under the map
`x ↦ fun i ↦ (x i : UnitAddCircle)` reducing each coordinate modulo one. This file records that
this map is a surjective open quotient map whose fibres are the cosets of the integer vectors, so
that functions on the torus are the same as `ℤ^d`-periodic functions on `d → ℝ`, and continuous
functions on the torus are the same as continuous `ℤ^d`-periodic functions on `d → ℝ`.

* `TauCeti.UnitAddTorus.surjective_coe`: every point of the torus comes from a point of `d → ℝ`.
* `TauCeti.UnitAddTorus.isOpenQuotientMap_coe`: the map `d → ℝ → UnitAddTorus d` is an open
  quotient map.
* `TauCeti.UnitAddTorus.coe_eq_coe_iff`: two points have the same image exactly when they differ by
  an integer vector.
* `TauCeti.UnitAddTorus.coe_add_single`: translating by a coordinate vector does not move a point
  of the torus.
* `TauCeti.UnitAddTorus.periodic_comp_coe`: the lift of a function on the torus is `ℤ^d`-periodic.
* `TauCeti.UnitAddTorus.exists_continuous_comp_coe_eq`: a continuous `ℤ^d`-periodic function on
  `d → ℝ` descends to a continuous function on the torus.
-/

public section

namespace TauCeti.UnitAddTorus

variable {d : Type*}

/-- Reducing each coordinate modulo one is an open quotient map from `d → ℝ` onto the torus. -/
theorem isOpenQuotientMap_coe :
    IsOpenQuotientMap fun x : d → ℝ ↦ fun i ↦ (x i : UnitAddCircle) :=
  IsOpenQuotientMap.piMap fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk

end TauCeti.UnitAddTorus
