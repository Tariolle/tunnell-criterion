/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Backport.Patch.Mathlib.Algebra.Ring.Equiv
public import Backport.Patch.Mathlib.Algebra.Ring.Parity


/-!
If a regular element `a` divides every value of a linear functional `f : M →ₗ[R] R`, then `f`
is `a` times a linear functional (`LinearMap.exists_smul_eq_of_forall_dvd`). The quotients
`f x / a` are unique because `a` is cancellable, and their uniqueness makes them linear.
-/

public section

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {a : R}
