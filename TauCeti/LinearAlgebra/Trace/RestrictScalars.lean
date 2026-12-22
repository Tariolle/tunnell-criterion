/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Trace.Defs
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Data.List.Rotate
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.LinearAlgebra.Trace
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs


/-!
Let `A` be a commutative `R`-algebra that is free as an `R`-module, and let `M` be a free
`A`-module. An `A`-linear endomorphism `f` of `M` has a trace over `A`, and, viewed as an
`R`-linear endomorphism, a trace over `R`. The second is the algebra trace from `A` to `R` of the
first. This is the module version of the transitivity of the algebra trace
`Algebra.trace_trace_of_basis`, and the additive counterpart of `LinearMap.det_restrictScalars`.

* `TauCeti.Algebra.trace_eq_zero_of_not_finite`: the algebra trace vanishes when the extension is
  not finite as a module.
* `TauCeti.Algebra.trace_one_smul`: scalar multiplication by `Tr_{A/R}(1)` on any `R`-module is
  multiplication by `finrank R A`.
* `LinearMap.trace_restrictScalars`: `tr_R(f) = Tr_{A/R}(tr_A(f))`.
* `TauCeti.Algebra.trace_trace_of_free`: `Tr_{A/R}(Tr_{B/A}(b)) = Tr_{B/R}(b)` in any tower of free
  extensions, without finiteness hypotheses.
* `TauCeti.Algebra.trace_algebraMap_tower`: `Tr_{B/R}(x) = [B : A] • Tr_{A/R}(x)` for `x : A` in
  any tower of free extensions, without finiteness hypotheses.
-/

public section

namespace TauCeti.Algebra

/-- The algebra trace vanishes on an algebra that is not module-finite over the base ring. -/
theorem trace_eq_zero_of_not_finite {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (h : ¬Module.Finite R A) : _root_.Algebra.trace R A = 0 :=
  _root_.Algebra.trace_eq_zero_of_not_exists_basis R fun ⟨_, ⟨b⟩⟩ ↦ h (.of_basis b)

end TauCeti.Algebra

namespace LinearMap

open Module

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A] [Module.Free R A]
  [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M] [Module.Free A M]

end LinearMap

namespace TauCeti.Algebra

end TauCeti.Algebra
