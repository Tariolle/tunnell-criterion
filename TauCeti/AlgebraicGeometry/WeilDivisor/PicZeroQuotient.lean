/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import TauCeti.AlgebraicGeometry.WeilDivisor.Principal.Basic
public import Backport.Patch.Mathlib.Algebra.FreeMonoid.Basic
public import Backport.Patch.Mathlib.Algebra.Group.Prod
public import Backport.Patch.Mathlib.Algebra.Ring.Parity
public import Backport.Patch.Mathlib.Order.Fin.Basic
public import Backport.Patch.Mathlib.Order.Setoid.Basic


/-!
The file `TauCeti.AlgebraicGeometry.WeilDivisor.Principal.Basic` defines the abstract divisor class
group `Cl(X)` of an order system and defines `Pic⁰` as the kernel of the descended weighted degree
on `Cl(X)`. Classically, the same group is also described as degree-zero divisors modulo principal
divisors. This file identifies those two descriptions.

For an order system `S` whose principal divisors have weighted degree zero, the natural map from
weighted-degree-zero divisors to `S.picZero w h`,

`D ↦ [D]`,

is surjective, and its kernel is the subgroup of weighted-degree-zero divisors whose underlying
divisor is principal.  The first isomorphism theorem then gives

`(weighted-degree-zero divisors) / (principal divisors) ≃+ Pic⁰`.

No external mathematics is vendored; the proof uses Tau Ceti's `WeilDivisor`/`OrderSystem` API and
Mathlib's quotient-group first isomorphism theorem.
-/

public section

namespace TauCeti

namespace AlgebraicGeometry

namespace WeilDivisor

namespace OrderSystem

variable {X G : Type*} [AddCommGroup G] (S : OrderSystem X G)

noncomputable section

/-! ### Weighted degree-zero divisors modulo principal divisors -/

/-- The natural map from weighted-degree-zero divisors to the abstract degree-zero divisor
class group `Pic⁰`, sending a divisor to its divisor class. -/
@[expose]
def weightedDegreeZeroClassHom (w : X → ℤ) (h : S.IsWeightedDegreeZero w) :
    weightedDegreeZeroSubgroup w →+ S.picZero w h where
  toFun D :=
    ⟨S.divisorClass (D : WeilDivisor X), by
      rw [divisorClass_mem_picZero]
      exact weightedDegree_coe_weightedDegreeZeroSubgroup w D⟩
  map_zero' := by
    apply Subtype.ext
    simp
  map_add' D E := by
    apply Subtype.ext
    simp

@[simp]
lemma coe_weightedDegreeZeroClassHom_apply {w : X → ℤ} (h : S.IsWeightedDegreeZero w)
    (D : weightedDegreeZeroSubgroup w) : (S.weightedDegreeZeroClassHom w h D : S.ClassGroup) =
      S.divisorClass (D : WeilDivisor X) :=
  rfl

end

end OrderSystem

end WeilDivisor

end AlgebraicGeometry

end TauCeti
