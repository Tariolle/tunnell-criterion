/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Exponent
public import Mathlib.NumberTheory.MulChar.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import TauCeti.RingTheory.RootsOfUnity.Basic
public import Backport.Patch.Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Backport.Patch.Mathlib.Algebra.Ring.GeomSum
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.GroupTheory.Subgroup.Simple
public import Backport.Patch.Mathlib.LinearAlgebra.Pi
public import Backport.Patch.Mathlib.RingTheory.Ideal.Maps
public import Backport.Patch.Mathlib.RingTheory.Localization.FractionRing


/-!
To show that a multiplicative character takes values in a subset containing zero, it suffices
to check the values on units. This applies, for example, to subfields and subrings containing
the character values on units, since a multiplicative character vanishes on nonunits.

The trivial character takes only the values `0` and `1`, on nonunits and units respectively, so
it is unchanged by transport along a homomorphism of the domain that reflects units (such as an
isomorphism) and a homomorphism of the coefficients (`MulChar.map_one_apply`). Moreover, if a
homomorphism `f` of the coefficients carries `χ` to `χ'` along any map `e` of the domains, that is
`f (χ a) = χ' (e a)`, then it also carries `χ⁻¹` to `χ'⁻¹` and every power `χ ^ n` to `χ' ^ n`.
This is how Galois automorphisms of a number field act on characters such as power residue
symbols.

Since `(-1) * (-1) = 1`, every multiplicative character satisfies `χ (-1) * χ (-1) = 1`
(`MulChar.apply_neg_one_mul_self`), so `χ (-1) = ±1` when the coefficients form a domain; in
the form used for parity conditions, `χ (-1)` is `(-1) ^ k` or `-(-1) ^ k` for every `k`
(`MulChar.apply_neg_one_eq_neg_one_pow_or`). The same holds for every integer power of `χ (-1)`
(`MulChar.apply_neg_one_zpow_mul_self`).

A character of order dividing two is `1` at the square of every unit
(`MulChar.apply_sq_eq_one_of_sq_eq_one`). An integer-valued character pushed into a ring along
`Int.castRingHom` takes the casts of its integer values
(`MulChar.ringHomComp_intCast_apply_of_apply_eq`).

The trivial character is quadratic (`MulChar.isQuadratic_one`), and `MulChar.equivToUnitHom` and
its inverse carry the trivial character `1` and the trivial unit homomorphism `1` to each other
(`MulChar.equivToUnitHom_one`, `MulChar.equivToUnitHom_symm_one`, `MulChar.toUnitHom_one`).

Pushing a character along an injective ring homomorphism of the coefficients preserves its order
(`MulChar.orderOf_ringHomComp`). If `χ ^ n = 1` and a ring endomorphism `σ` of a domain sends a
primitive `n`-th root of unity `μ` to `μ ^ t`, then `σ ∘ χ = χ ^ t` (`MulChar.ringHomComp_eq_pow`).
The order of a character divides the exponent of `Mˣ` (`MulChar.orderOf_dvd_exponent`), with
equality for a character that is injective on units
(`MulChar.orderOf_eq_exponent_of_injective_toUnitHom`).

A quadratic character takes the value `1` or `-1` at every unit
(`MulChar.IsQuadratic.apply_eq_one_or_eq_neg_one`), so it is trivial when `2 = 0` in the
coefficient ring (`MulChar.IsQuadratic.eq_one_of_two_eq_zero`). Quadratic characters are closed
under multiplication (`MulChar.IsQuadratic.mul`), and hence a
finite product of quadratic characters is quadratic (`MulChar.isQuadratic_prod`).

A character satisfies `χ ^ d = 1` if and only if it is trivial on the `d`-th powers of units
(`MulChar.pow_eq_one_iff_forall_mem_range_apply_eq_one`). At a unit `v`, the inverse character
takes the value `χ⁻¹ v = χ v⁻¹` (`MulChar.inv_apply_coe`), and a finite product of characters
takes the product of their values (`MulChar.prod_apply_coe`). With values in a domain, the sum of
a character over a finite commutative monoid `M` is the cast of `#Mˣ` for the trivial character
and zero otherwise (`MulChar.sum_eq_ite`). A nontrivial character still sums to zero after a
dilation (`MulChar.sum_apply_mul_eq_zero_of_ne_one`) or, on a finite ring, a translation
(`MulChar.sum_apply_add_eq_zero_of_ne_one`) of its argument.

With values in a commutative group with zero, an integer power of a character at a unit is the
integer power of its value (`MulChar.zpow_apply_coe_eq_zpow`), the `ℤ`-exponent form of Mathlib's
`MulChar.pow_apply_coe`.

On a monoid with finitely many units, every value of a character is an algebraic integer
(`MulChar.isIntegral_apply`): `0` at nonunits and a root of unity at units.

On a monoid with zero without zero divisors, a product of character values `∏ⱼ χⱼ(yⱼ)` vanishes
when `∏ⱼ yⱼ = 0` (`MulChar.prod_apply_eq_zero_of_prod_eq_zero`).

A character vanishes off the units, so a sum `∑ₐ χ(a) f(a)` over a finite monoid is the same sum
over its units (`MulChar.sum_mul_eq_sum_units`). On the units, the restriction
`(χ : M →* R).comp (Units.coeHom M)` of `χ` is evaluated by `MulChar.coe_comp_coeHom_apply`.

On a finite commutative ring, the convolution `S(t) = ∑ x, χ x ψ (t - x)` of two characters
satisfies `S(u t) = (χ ψ)(u) S(t)` for every unit `u` (`MulChar.sum_mul_apply_mul_sub_eq`), with
values in any commutative semiring.
-/

public section

namespace MulChar

/-- A multiplicative character takes a value at `-1` whose square is `1`. -/
@[simp]
theorem apply_neg_one_mul_self {R R' : Type*} [CommMonoid R] [HasDistribNeg R]
    [CommMonoidWithZero R'] (χ : MulChar R R') : χ (-1) * χ (-1) = 1 := by
  rw [← map_mul, neg_one_mul, neg_neg, map_one]



/-- The product of two quadratic characters is quadratic. -/
theorem IsQuadratic.mul {M R : Type*} [CommMonoid M] [CommRing R] {χ ψ : MulChar M R}
    (hχ : χ.IsQuadratic) (hψ : ψ.IsQuadratic) : (χ * ψ).IsQuadratic := by
  intro a
  rw [mul_apply]
  rcases hχ a with h | h | h <;> rcases hψ a with h' | h' | h' <;> simp [h, h']

/-- The trivial character is quadratic. -/
@[simp]
theorem isQuadratic_one {M R : Type*} [CommMonoid M] [CommRing R] :
    (1 : MulChar M R).IsQuadratic := by
  intro a
  by_cases ha : IsUnit a
  · exact Or.inr (Or.inl (one_apply ha))
  · exact Or.inl (map_nonunit 1 ha)

/-- A finite product of quadratic characters is quadratic. -/
theorem isQuadratic_prod {M R ι : Type*} [CommMonoid M] [CommRing R]
    {s : Finset ι} {χ : ι → MulChar M R} (hχ : ∀ i ∈ s, (χ i).IsQuadratic) :
    (∏ i ∈ s, χ i).IsQuadratic :=
  Finset.prod_induction χ IsQuadratic (fun _ _ ↦ IsQuadratic.mul) isQuadratic_one hχ

/-- A character satisfies `χ ^ d = 1` if and only if it is trivial on the `d`-th powers of units. -/
theorem pow_eq_one_iff_forall_mem_range_apply_eq_one {M R : Type*} [CommMonoid M]
    [CommMonoidWithZero R] (χ : MulChar M R) (d : ℕ) :
    χ ^ d = 1 ↔ ∀ h ∈ (powMonoidHom d : Mˣ →* Mˣ).range, χ h = 1 := by
  simp only [eq_one_iff, MonoidHom.mem_range, powMonoidHom_apply, forall_exists_index,
    forall_apply_eq_imp_iff, pow_apply_coe, Units.val_pow_eq_pow_val, map_pow]

/-- A nontrivial character with values in a domain sums to zero against any dilation:
`∑ᵤ χ(a u) = 0`. For a unit `a` this reindexes Mathlib's `MulChar.sum_eq_zero_of_ne_one`; for a
nonunit `a` every term vanishes. -/
theorem sum_apply_mul_eq_zero_of_ne_one {M R : Type*} [CommMonoid M] [Fintype M] [CommRing R]
    [IsDomain R] {χ : MulChar M R} (hχ : χ ≠ 1) (a : M) : ∑ u, χ (a * u) = 0 := by
  by_cases ha : IsUnit a
  · obtain ⟨b, rfl⟩ := ha
    rw [b.mulLeft_bijective.sum_comp χ, sum_eq_zero_of_ne_one hχ]
  · exact Finset.sum_eq_zero fun u _ ↦ χ.map_nonunit fun h ↦ ha (isUnit_of_mul_isUnit_left h)

/-- The restriction of a multiplicative character to the units, as a monoid homomorphism, takes
the values of the character. -/
@[simp] theorem coe_comp_coeHom_apply {M R : Type*} [CommMonoid M] [CommMonoidWithZero R]
    (χ : MulChar M R) (u : Mˣ) :
    ((χ : M →* R).comp (Units.coeHom M)) u = χ u :=
  rfl

/-- A sum twisted by a multiplicative character only sees the units:
`∑ₐ χ(a) f(a) = ∑ᵤ χ(u) f(u)`. -/
theorem sum_mul_eq_sum_units {M R : Type*} [CommMonoid M] [CommSemiring R] [Fintype M]
    [Fintype Mˣ] (χ : MulChar M R) (f : M → R) :
    ∑ a, χ a * f a = ∑ u : Mˣ, χ u * f u := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨Units.val, Units.val_injective⟩))
    fun a _ ha ↦ ?_, Finset.sum_map]
  · rfl
  · have ha' : ¬ IsUnit a := fun ⟨u, hu⟩ ↦ ha (by simp [← hu])
    simp [χ.map_nonunit ha']

/-- **Scaling the shift of a convolution.** On a finite commutative ring, for a unit `u` and any
`t`, `∑ x, χ x ψ (u t - x) = (χ ψ)(u) ∑ x, χ x ψ (t - x)`, by the substitution `x = u y`. This is
the two-character case of `TauCeti.multiJacobiSum_mul_of_isUnit`, with values in a commutative
semiring. -/
theorem sum_mul_apply_mul_sub_eq {F R : Type*} [CommRing F] [Fintype F] [CommSemiring R]
    (χ ψ : MulChar F R) (u : Fˣ) (t : F) :
    ∑ x, χ x * ψ (u * t - x) = (χ * ψ) u * ∑ x, χ x * ψ (t - x) := by
  rw [Finset.mul_sum,
    ← Fintype.sum_bijective ((u : F) * ·) u.mulLeft_bijective _ _ fun _ ↦ rfl]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← mul_sub, map_mul, map_mul, mul_apply]
  ring

section Transport

variable {R S R' R'' F : Type*} [CommMonoid R] [CommMonoid S] [CommMonoidWithZero R']
  [CommMonoidWithZero R''] [FunLike F R' R''] [MonoidWithZeroHomClass F R' R''] {f : F}
  {e : R → S} {χ : MulChar R R'} {χ' : MulChar S R''}

end Transport

end MulChar
