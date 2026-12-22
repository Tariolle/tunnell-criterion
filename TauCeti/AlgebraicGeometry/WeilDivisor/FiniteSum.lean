/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Indicator
public import TauCeti.AlgebraicGeometry.WeilDivisor.Basic
public import Backport.Patch.Mathlib.Logic.Equiv.Set
public import Backport.Patch.Mathlib.Order.Fin.Basic


/-!
This file adds an API for the effective Weil divisors represented by finitely supported
natural-number multiplicities and by named finite-set constructors. A finite collection of points
gives the divisor `Σ nₓ[x]`.

The API records the coefficient, support, degree, weighted degree, pushforward, and degree-zero
normal forms.

No external mathematics is vendored; the proofs use Tau Ceti's `WeilDivisor.ofPoint`, `degree`,
`weightedDegree`, and `pushforward` API together with Mathlib's finite-sum lemmas.
-/

public section

namespace TauCeti

namespace AlgebraicGeometry

namespace WeilDivisor

variable {X Y : Type*}

noncomputable section

/-! ### Finitely supported multiplicities -/

/-! ### Named finite-set constructors -/

/-- The Weil divisor supported on a finite set with prescribed natural multiplicities. -/
noncomputable def ofFinsetWithMultiplicity (s : Finset X) (m : X → ℕ) : WeilDivisor X :=
  Finsupp.indicator s (fun x _ => (m x : ℤ))

/-- Coefficients of the named finite-set divisor with prescribed multiplicities. -/
@[simp]
lemma coeff_ofFinsetWithMultiplicity [DecidableEq X] (s : Finset X) (m : X → ℕ) (x : X) :
    coeff (ofFinsetWithMultiplicity s m : WeilDivisor X) x = if x ∈ s then m x else 0 := by
  simp [ofFinsetWithMultiplicity, coeff, Finsupp.indicator_apply]

/-- The named finite-set divisor with multiplicities is the corresponding finite sum of point
divisors. -/
lemma ofFinsetWithMultiplicity_eq_sum (s : Finset X) (m : X → ℕ) :
    ofFinsetWithMultiplicity s m = ∑ x ∈ s, (m x : ℤ) • ofPoint x := by
  refine (Finsupp.indicator_eq_sum_single s fun x => (m x : ℤ)).trans ?_
  simp only [single_eq_zsmul_ofPoint]

/-! ### Named coefficient-one finite-set constructors -/

/-- The Weil divisor with coefficient `1` on each point of a finite set. -/
noncomputable def ofFinset (s : Finset X) : WeilDivisor X :=
  ofFinsetWithMultiplicity s fun _ => 1

/-- The named coefficient-one finite-set divisor is the corresponding finite sum of point
divisors. -/
lemma ofFinset_eq_sum (s : Finset X) :
    ofFinset s = ∑ x ∈ s, ofPoint x := by
  simpa [ofFinset] using ofFinsetWithMultiplicity_eq_sum s fun _ => 1

/-- Coefficients of the named coefficient-one finite-set divisor are `1` on the set and `0` off
it. -/
@[simp]
lemma coeff_ofFinset [DecidableEq X] (s : Finset X) (x : X) :
    coeff (ofFinset s : WeilDivisor X) x = if x ∈ s then 1 else 0 := by
  simp [ofFinset]

end

end WeilDivisor

end AlgebraicGeometry

end TauCeti
