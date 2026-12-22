/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.WeilDivisor.Action
public import TauCeti.FieldTheory.FunctionField.Divisor.Principal
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois


/-!
An `F`-automorphism `σ` of `F'` permutes the places of `F' / k`
(`TauCeti.Place.instMulActionAlgEquiv`), hence permutes the divisors of `F' / k`. Taking the
middle field to be `k` itself, this is the action of `Aut(F'/k)` on the divisor group of
`F' / k`.

The formal action is the one a permutation of the points induces on formal divisors
(`TauCeti.AlgebraicGeometry.WeilDivisor.instDistribMulAction`, a scoped instance), registered
here globally as `TauCeti.Divisor.instDistribMulActionAlgEquiv`: automorphisms do not act on the
integer coefficients, so there is no competing action. What is new here is that it is
compatible with the two pieces of structure that make a formal divisor a divisor of a function
field. The degree is preserved, because an automorphism identifies the residue field of `σ • P`
with that of `P` over the constants; and the divisor map `z ↦ div z` is equivariant, so the
action carries principal divisors to principal divisors and descends to divisor classes.

* `TauCeti.Divisor.degree_smul`: an automorphism preserves the degree of a divisor;
* `TauCeti.Divisor.principal_smul`: `div (σ z) = σ • div z`, the equivariance of the principal
  divisor map;
* `TauCeti.Divisor.smul_mem_principalSubgroup_iff` and
  `TauCeti.Divisor.linearlyEquivalent_smul_iff`: the action preserves the principal divisors and
  linear equivalence, so it descends to the divisor classes.

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section I.4 for divisors and Section III.5 for the automorphism action on places.
* G. D. Villa Salvador, *Topics in the Theory of Algebraic Function Fields*, Birkhäuser, 2006,
  Chapter 9, for automorphism groups of function fields.
-/

public section

namespace TauCeti

namespace Divisor

universe u v v'

variable {k : Type u} {F : Type v} {F' : Type v'}
variable [Field k] [Field F] [Field F']
variable [Algebra k F] [Algebra k F'] [Algebra F F'] [IsScalarTower k F F']
variable (σ : F' ≃ₐ[F] F')

open scoped AlgebraicGeometry.WeilDivisor in
/-- **The automorphism group acts on the divisors** by moving the places: the specialization of
the point-pushforward action on formal divisors to the action of `F' ≃ₐ[F] F'` on places. -/
noncomputable instance instDistribMulActionAlgEquiv :
    DistribMulAction (F' ≃ₐ[F] F') (Divisor k F') :=
  AlgebraicGeometry.WeilDivisor.instDistribMulAction

/-- **The principal divisor map is equivariant**: an automorphism carries `div z` to
`div (σ z)`. -/
@[simp]
theorem principal_smul (hF : IsFunctionField k F') (z : F'ˣ) :
    principal hF (Units.map (σ : F' →* F') z) = σ • principal hF z := by
  refine AlgebraicGeometry.WeilDivisor.ext fun Q ↦ ?_
  rw [coeff_principal, AlgebraicGeometry.WeilDivisor.coeff_smul, coeff_principal,
    Place.ord_smul, AlgEquiv.aut_inv, AlgEquiv.symm_symm]
  simp

end Divisor

end TauCeti
