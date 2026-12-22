/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Hom.Instances
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
public import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Set.Operations
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.GroupTheory.Exponent
public import Backport.Patch.Mathlib.FieldTheory.IntermediateField.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic


/-!
This file records a criterion for a root of unity congruent to `1` modulo an ideal to equal `1`,
and counts the square roots of unity in a domain in which `2 ≠ 0`; in any domain the number of
`n`-th roots of unity divides `n`, and a finite group of `N` units is the group of `N`-th roots
of unity. It transfers `HasEnoughRootsOfUnity` along an injective homomorphism into a domain,
and with it the nonemptiness of `primitiveRoots n R`. For a prime
`p` it relates the triviality of the `p`th roots of unity to the absence of a primitive one. It
also records that roots of unity, and hence the values of a character of a finite group, are
integral over `ℤ`. It identifies the `n`-torsion of a unit group, written additively, and the
kernel of the `n`-th power map of a commutative group with the `n`-th roots of unity, and shows
that homomorphisms out of an `n`-torsion monoid into `Mˣ` factor uniquely through `μₙ(M)`.
Finally, for `n ∣ m` it records the power map from the `m`-th to the `n`-th roots of unity.

* `TauCeti.negOneRootsOfUnity`: the square root of unity `-1` in a commutative ring.

* `TauCeti.torsionByUnitsEquivRootsOfUnity`: the `n`-torsion of `Mˣ`, written additively, is
  `μₙ(M)`, written additively.
* `TauCeti.powMonoidHomKerEquivRootsOfUnity`: in a commutative group, the kernel of the `n`-th
  power map is `μₙ`.
* `TauCeti.rootsOfUnityPowOfDvd`: for `n ∣ m`, the power map `η ↦ η ^ (m / n)` from `μₘ(M)` to
  `μₙ(M)`.
  Its kernel consists of the `(m / n)`-th roots of unity
  (`TauCeti.mem_ker_rootsOfUnityPowOfDvd_iff`).

* `rootsOfUnity.pow_eq_one`: an element of `rootsOfUnity k M` has `k`-th power `1` in that
  subgroup.
* `TauCeti.compHom_subtype_rootsOfUnity_bijective`: postcomposition with
  `(rootsOfUnity n M).subtype` is bijective on homomorphisms out of a monoid whose elements satisfy
  `g ^ n = 1`.
* `IsOfFinOrder.isIntegral`: a finite-order element of a commutative ring is integral over `ℤ`.
* `MonoidHom.isIntegral_coe_apply`: the values of a homomorphism from a finite group to the units
  of a commutative ring are integral over `ℤ`.

* `TauCeti.eq_one_of_pow_eq_one_of_sub_one_mem`: in a commutative ring without zero divisors, a
  root of unity that is congruent to `1` modulo an ideal not containing its order is `1`.
* `TauCeti.mul_sub_one_ne_zero_of_pow_eq_one`: if `ζ ^ n = 1` and `y ^ n ≠ 1`, then `ζ * y - 1 ≠ 0`,
  which supplies the nonzero denominators in root averaging.
* `TauCeti.subsingleton_rootsOfUnity_prime_pow`: in a reduced commutative ring of exponential
  characteristic `p`, the group of `pʲ`-th roots of unity is trivial.
* `TauCeti.card_rootsOfUnity_two`: in a domain in which `2 ≠ 0`, the group `μ₂ = {±1}` has two
  elements.
* `TauCeti.card_rootsOfUnity_dvd`: in a domain, the number of `n`-th roots of unity divides `n`.
* `Subgroup.eq_rootsOfUnity_natCard`: in a domain, a finite group of `N` units is the group of
  `N`-th roots of unity.
* `TauCeti.exponent_pi_rootsOfUnity_cast_ne_zero`: in a domain, the exponent of a finite product
  of groups `μ_{n i}` is nonzero as soon as each `n i` is.
* `IsPrimitiveRoot.neg_one_of_two_ne_zero`: when `2 ≠ 0`, `-1` is a primitive square root of
  unity.
* `IsPrimitiveRoot.neg_of_odd`: when `2 ≠ 0`, the negative of a primitive root of unity of odd
  order `n` is a primitive `2n`-th root of unity.
* `IsPrimitiveRoot.sq_eq_neg_one`: a primitive fourth root of unity squares to `-1`.
* `IsPrimitiveRoot.one_add_add_sq`: a primitive cube root of unity is a root of `1 + X + X²`.
* `IsPrimitiveRoot.sum_pow_pow_eq` and `IsPrimitiveRoot.sum_prod_pow_pow_eq`: orthogonality of
  the characters `a ↦ (ζ ^ e) ^ a` of `ℤ ⧸ m`, in one and in several variables, together with
  `IsPrimitiveRoot.sum_zpow_pow_eq` and `IsPrimitiveRoot.sum_prod_pow_mul_inv_pow_eq` in a field.
* `HasEnoughRootsOfUnity.of_injective`: a domain receiving an injective homomorphism from a
  commutative monoid with enough `n`-th roots of unity has enough `n`-th roots of unity.
* `HasEnoughRootsOfUnity.primitiveRoots_nonempty` and
  `HasEnoughRootsOfUnity.primitiveRoots_nonempty_of_injective`: with enough `n`-th roots of unity,
  `primitiveRoots n R` is nonempty, also after an injective homomorphism into a domain.
* `TauCeti.natCast_card_ne_zero_of_hasEnoughRootsOfUnity`: a domain with enough roots of unity
  for the exponent of a finite group `G` has `#G ≠ 0`.
* `TauCeti.rootsOfUnity_eq_bot_iff`: for a prime `p`, the `p`th roots of unity are trivial
  exactly when there is no primitive `p`th root of unity.
* `TauCeti.finite_torsionBy_additive_units`: the `n`-torsion of `Mˣ`, written additively, is
  finite when the `n`-th roots of unity are, for instance in a domain for `n ≠ 0`.
* `TauCeti.exists_rootsOfUnity_isPrimitiveRoot_of_dvd`: for `k ∣ m`, if `M` has enough `k`-th roots
  of unity, then some `m`-th root of unity is a primitive `k`-th root of unity.
* `TauCeti.natCard_powMonoidHom_ker`: with enough `n`-th roots of unity, the kernel of the `n`-th
  power map has `n` elements.
-/

public section

noncomputable section

namespace TauCeti

/-- An injective monoid homomorphism is injective on roots of unity. -/
theorem restrictRootsOfUnity_injective {R S F : Type*} [CommMonoid R] [CommMonoid S]
    [FunLike F R S] [MonoidHomClass F R S] (f : F) (n : ℕ) (hf : Function.Injective f) :
    Function.Injective (restrictRootsOfUnity f n) :=
  fun _ _ h ↦ Subtype.ext (Units.map_injective hf (congrArg Subtype.val h))

variable {R : Type*} [CommRing R]

/-- In a commutative ring without zero divisors, a root of unity that is congruent to `1` modulo an
ideal not containing its order is equal to `1`. -/
theorem eq_one_of_pow_eq_one_of_sub_one_mem [NoZeroDivisors R] {I : Ideal R} {n : ℕ}
    (hn : (n : R) ∉ I) {ζ : R} (hζ : ζ ^ n = 1) (hmem : ζ - 1 ∈ I) : ζ = 1 := by
  by_contra hne
  have : Nontrivial R := ⟨⟨ζ, 1, hne⟩⟩
  let : IsDomain R := NoZeroDivisors.to_isDomain R
  exact hn (I.mem_of_dvd (sub_one_dvd_natCast_of_pow_eq_one hζ hne) hmem)

/-- In a commutative ring without zero divisors, a primitive fourth root of unity is a square root
of `-1`: its square is a primitive square root of unity. -/
theorem _root_.IsPrimitiveRoot.sq_eq_neg_one [NoZeroDivisors R] {ζ : R}
    (hζ : IsPrimitiveRoot ζ 4) : ζ ^ 2 = -1 :=
  (hζ.pow (by norm_num) (by norm_num : 4 = 2 * 2)).eq_neg_one_of_two_right

/-- In a commutative ring without zero divisors, a primitive cube root of unity is a root of
`1 + X + X²`. -/
theorem _root_.IsPrimitiveRoot.one_add_add_sq [NoZeroDivisors R] {ζ : R}
    (hζ : IsPrimitiveRoot ζ 3) : 1 + ζ + ζ ^ 2 = 0 := by
  have h : (ζ - 1) * (1 + ζ + ζ ^ 2) = 0 := by linear_combination hζ.pow_eq_one
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (hζ.ne_one (by norm_num)))


/-- **Orthogonality of characters.** In a domain, the sum of the powers `(ζ ^ e) ^ a` over `a < m`
of a primitive `m`-th root of unity `ζ` is `m` if `m` divides `e`, and zero otherwise. -/
theorem _root_.IsPrimitiveRoot.sum_pow_pow_eq [IsDomain R] {ζ : R} {m : ℕ}
    (hζ : IsPrimitiveRoot ζ m) (e : ℕ) :
    ∑ a : Fin m, (ζ ^ e) ^ (a : ℕ) = if m ∣ e then (m : R) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun a ↦ (ζ ^ e) ^ a)]
  split_ifs with h
  · simp [(hζ.pow_eq_one_iff_dvd e).mpr h]
  · have h1 : ζ ^ e - 1 ≠ 0 := sub_ne_zero.mpr fun h' ↦ h ((hζ.pow_eq_one_iff_dvd e).mp h')
    refine (mul_eq_zero.mp ?_).resolve_left h1
    rw [mul_geom_sum, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, sub_self]

/-- **Orthogonality of characters, for an integral exponent.** In a field, the sum of the powers
`(ζ ^ e) ^ a` over `a < m` of a primitive `m`-th root of unity `ζ` is `m` if `m` divides the integer
`e`, and zero otherwise. -/
theorem _root_.IsPrimitiveRoot.sum_zpow_pow_eq {K : Type*} [Field K] {ζ : K} {m : ℕ}
    (hζ : IsPrimitiveRoot ζ m) (e : ℤ) :
    ∑ a : Fin m, (ζ ^ e) ^ (a : ℕ) = if (m : ℤ) ∣ e then (m : K) else 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hr : (e % m).toNat = e % m := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  -- Reduce the exponent modulo `m`, where `ζ ^ m = 1`.
  have he : ζ ^ e = ζ ^ (e % m).toNat := by
    conv_lhs => rw [← Int.mul_ediv_add_emod e m]
    rw [zpow_add₀ (hζ.ne_zero hm.ne'), zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow, one_mul]
    nth_rw 1 [← hr]
    rw [zpow_natCast]
  rw [he, hζ.sum_pow_pow_eq]
  simp only [← Int.natCast_dvd_natCast, hr, Int.dvd_iff_emod_eq_zero, Int.emod_emod]

end TauCeti
