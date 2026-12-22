/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.NumberTheory.DirichletCharacter.Conductor
public import TauCeti.NumberTheory.MulChar.Basic
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Backport.Patch.Mathlib.Algebra.Star.MonoidHom
public import Backport.Patch.Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Backport.Patch.Mathlib.NumberTheory.DirichletCharacter.Basic
public import Backport.Patch.Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic


/-!
Being quadratic is preserved by lifting a Dirichlet character to a multiple of its level, and
reflected by it when the target level is nonzero. Together with the fact that a product of
quadratic multiplicative characters is quadratic (`MulChar.IsQuadratic.mul`, in
`TauCeti.NumberTheory.MulChar.Basic`), this shows that the product `χ.mul ψ` of characters of
different levels, taken at their common level, is quadratic.

At a prime level `p`, a nonprincipal quadratic character takes the value `-1` at some unit, which
is then a nonsquare; since the product of two nonsquares is a square, it takes the value `-1` at
every nonsquare, and so it is the Legendre character `quadraticChar (ZMod p)`. For odd `p`, with
values in a nontrivial ring of characteristic other than `2`, the Legendre character is
nonprincipal, so its lift to any nonzero multiple of `p` has conductor `p`. (At `p = 2` the
Legendre character is principal and has conductor `1`.)

A complex Dirichlet character whose values are all real is quadratic, since its values at units
have absolute value one.

* `MulChar.IsQuadratic.changeLevel`: lifting a quadratic Dirichlet character to a multiple of its
  level leaves it quadratic.
* `DirichletCharacter.isQuadratic_changeLevel_iff`: at a nonzero target level, a lifted
  character is quadratic exactly when the original character is quadratic.
* `DirichletCharacter.isQuadratic_mul`: the common-level product of two quadratic characters is
  quadratic.
* `DirichletCharacter.isQuadratic_mul_iff_right`: for quadratic `χ` of nonzero level, `χ.mul ψ` is
  quadratic if and only if `ψ` is quadratic.
* `MulChar.IsQuadratic.primitiveCharacter`: at a nonzero level, the primitive character of a
  quadratic character is quadratic.
* `DirichletCharacter.isQuadratic_iff_eq_one_or_eq_quadraticChar`: at a prime level, the quadratic
  characters are the principal one and the Legendre character.
* `DirichletCharacter.isPrimitive_quadraticChar`: the Legendre character of odd prime level is
  primitive.
* `DirichletCharacter.even_quadraticChar_iff`: the Legendre character of odd prime level is even
  exactly when the prime is `1` modulo `4`.
* `DirichletCharacter.conductor_changeLevel_quadraticChar`: for odd `p`, with values in a
  nontrivial ring of characteristic other than `2`, the Legendre character lifted to a nonzero
  multiple of `p` has conductor `p`.
* `DirichletCharacter.isQuadratic_of_forall_im_eq_zero`: a complex Dirichlet character with real
  values is quadratic.

H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I. Classical Theory*,
Cambridge University Press, 2007, §9.3, pp. 295–296.

M. A. Bennett and S. Siksek, *A conjecture of Erdős, supersingular primes and short character
sums*, Ann. of Math. 191 (2020). The second case in the proof of Proposition 6.1
(p. 372) applies the primitivity of the Legendre character at an odd prime level.
-/

public section

/-- Lifting a quadratic Dirichlet character to a multiple of its level leaves it quadratic. -/
theorem MulChar.IsQuadratic.changeLevel {R : Type*} [CommRing R]
    {n m : ℕ} {χ : DirichletCharacter R n} (hχ : χ.IsQuadratic) (h : n ∣ m) :
    (DirichletCharacter.changeLevel h χ).IsQuadratic := by
  intro a
  by_cases ha : IsUnit a
  · rw [← ha.unit_spec, DirichletCharacter.changeLevel_eq_cast_of_dvd]
    exact hχ _
  · exact Or.inl (MulChar.map_nonunit _ ha)

namespace DirichletCharacter

section Prime

variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime]

end Prime

end DirichletCharacter
