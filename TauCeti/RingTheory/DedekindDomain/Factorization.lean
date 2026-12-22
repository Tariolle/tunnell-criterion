/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Finite
public import Backport.Patch.Mathlib.RingTheory.DedekindDomain.Factorization


/-!
Facts about `Associates.count` and `FractionalIdeal.count` that Mathlib does not carry, together
with unit-level factorization of invertible fractional ideals and the finiteness, up to units, of
the divisors of a nonzero element. All of them hold in an arbitrary Dedekind domain.

* `IsDedekindDomain.HeightOneSpectrum.unitOfPrime`: a height-one prime regarded as an invertible
  fractional ideal.
* `IsDedekindDomain.HeightOneSpectrum.le_count_associates_iff_le_pow`: the multiplicity of `v` in
  a nonzero ideal `J` is at least `k` exactly when `v ^ k` contains `J`. The multiplicity here is
  `Associates.count`, as in Mathlib's `Ideal.count_associates_factors_eq`, and the statement turns
  it into a containment of ideals rather than a divisibility of `Associates`.
* `IsDedekindDomain.exists_finset_forall_dvd_exists_associated`: a nonzero element of a Dedekind
  domain has finitely many divisors up to units, because its principal ideal has finitely many
  ideal divisors.
* `Ideal.hasFiniteMulSupport_asIdeal_pow_of_le_count`: a family of prime powers whose exponents
  are bounded by the multiplicities of a fixed nonzero ideal has finite multiplicative support.
  Mathlib's `Ideal.hasFiniteMulSupport` is the case of the multiplicities themselves; the bounded
  form is what shows that an ideal `∏ᵥ 𝔭ᵥ ^ e v` is a finite product when the exponents are only
  known to be dominated by an actual factorization.
* `Ideal.count_finprod_asIdeal_pow`: an ideal defined as a finite product `∏ᵥ 𝔭ᵥ ^ e v` has
  multiplicity `e v` at `v`. Mathlib's `FractionalIdeal.count_finprod` is the fractional-ideal form
  with integer exponents.
* `IsDedekindDomain.HeightOneSpectrum.pairwise_isCoprime_pow`: powers of distinct height-one
  primes are pairwise coprime.
* `Ideal.count_prod_asIdeal_pow`: the multiplicity of a prime in a finite product of prime
  powers is its exponent.
* `Ideal.prod_asIdeal_pow_count_eq`: the prime-power factorisation over a finite set containing the
  support.
* `Ideal.prod_asIdeal_pow_eq_iff`: a finite product of prime powers over `S` equals a nonzero
  ideal exactly when each exponent is its multiplicity in the ideal.
* `Ideal.count_eq_zero_of_notMem_finite_factors`: primes outside the finite factor set have
  multiplicity zero.
* `Ideal.exists_prod_asIdeal_pow_eq`: a nonzero ideal is the product `∏_{𝔭 ∈ S} 𝔭 ^ e 𝔭` over
  any `Finset` `S` of the height-one primes dividing it, with nonzero exponents.
* `FractionalIdeal.hasFiniteMulSupport_zpow_count`: a family of powers indexed by the height one
  primes, with the multiplicities of a fixed fractional ideal as exponents, has finite
  multiplicative support. The bases are an arbitrary family in an arbitrary `DivInvMonoid`, since
  only the vanishing of almost all exponents matters.
* `FractionalIdeal.finprod_unitOfPrime_zpow_count`: unique factorization of an invertible
  fractional ideal as a finite product of powers of the `unitOfPrime`s.
* `FractionalIdeal.units_ext_count`: invertible fractional ideals with the same multiplicities at
  every height one prime are equal.
* `FractionalIdeal.mem_closure_unitOfPrime_of_count_eq_zero`: an invertible fractional ideal
  whose multiplicities vanish outside a set `T` of height one primes lies in the subgroup generated
  by the primes of `T`.
* `FractionalIdeal.count_coeIdeal_eq_zero_iff`: the multiplicity of `v` in a nonzero integral
  ideal vanishes exactly when `v` does not divide it.
* `FractionalIdeal.count_div`: the multiplicity of `I / J` is the difference of the multiplicities
  of `I` and `J`, for nonzero `I` and `J`. Mathlib's `count` API has `count_mul`, `count_inv`,
  `count_pow` and `count_zpow` but no division form.
* `FractionalIdeal.count_spanSingleton_div`: the same for principal fractional ideals.
* `FractionalIdeal.count_spanSingleton_algebraMap_eq_neg_log_intValuation`: the multiplicity at
  `v` of the principal fractional ideal of `r : A` is `-WithZero.log (v.intValuation r)`.
* `FractionalIdeal.count_spanSingleton_algebraMap_eq_zero_of_notMem`: an element of `A` outside a
  height one prime generates a principal fractional ideal of multiplicity zero at that prime.
* `FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation` and
  `FractionalIdeal.count_spanSingleton_eq_neg_log_valuation`: the multiplicity at `v` of the
  principal fractional ideal of `u : Kˣ` (or `a : K`) is `-WithZero.log (v.valuation K ·)`. This
  links Mathlib's `count` and the adic valuation.
* `IsDedekindDomain.HeightOneSpectrum.hasFiniteMulSupport_zpow_neg_log_valuation`: a family of
  powers indexed by the height-one primes with `-WithZero.log (v.valuation K a)` as exponents has
  finite multiplicative support.
* `FractionalIdeal.valuation_le_exp_neg_count_of_mem`: every element of a fractional ideal `I`
  has valuation at most `exp (-count K v I)` at `v`.
* `FractionalIdeal.valuation_le_one_of_mem_of_count_nonneg`: nonnegative multiplicity makes
  every element of a fractional ideal integral at that prime.

`le_count_associates_iff_le_pow` is adapted from Michael Stoll's elliptic-curves formalization
(`github.com/MichaelStollBayreuth/EllipticCurves`, `EllipticCurves/Mathlib/Basic.lean:381` at
commit `66889eada51a`, Apache 2.0), and the unit-level prime factorization
`FractionalIdeal.finprod_unitOfPrime_zpow_count` from `EllipticCurves/Mathlib/FractionalIdeal.lean`
at the same commit of that repository.
-/
public section

namespace IsDedekindDomain.HeightOneSpectrum

open scoped nonZeroDivisors

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- A height-one prime, regarded as an invertible fractional ideal. -/
noncomputable def unitOfPrime (v : HeightOneSpectrum R) (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] : (FractionalIdeal R⁰ K)ˣ :=
  Units.mk0 (v.asIdeal : FractionalIdeal R⁰ K) (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot)

/-- The fractional ideal underlying `v.unitOfPrime K` is `v.asIdeal`. -/
@[simp]
theorem coe_unitOfPrime (v : HeightOneSpectrum R) (K : Type*) [Field K] [Algebra R K]
  [IsFractionRing R K] :
    (v.unitOfPrime K : FractionalIdeal R⁰ K) = v.asIdeal := by
  rw [unitOfPrime]
  exact Units.val_mk0 _

/-- The multiplicity of `v` in a nonzero ideal `J` is at least `k` exactly when `v ^ k` contains
`J`. -/
theorem le_count_associates_iff_le_pow {A : Type*} [CommRing A] [IsDedekindDomain A]
    (v : HeightOneSpectrum A) {J : Ideal A} (hJ : J ≠ ⊥) (k : ℕ) :
    k ≤ (Associates.mk v.asIdeal).count (Associates.mk J).factors ↔ J ≤ v.asIdeal ^ k := by
  rw [← Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr hJ) v.associates_irreducible,
    ← Associates.mk_pow, Associates.mk_le_mk_iff_dvd, Ideal.dvd_iff_le]

end IsDedekindDomain.HeightOneSpectrum

namespace IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

end IsDedekindDomain

namespace Ideal

-- `Ideal.IsDedekindDomain` also exists, so the root namespace has to be named explicitly.
open _root_.IsDedekindDomain

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- A nonzero ideal factors as the product of its prime powers over any finite set containing
the primes with nonzero multiplicity. -/
theorem prod_asIdeal_pow_count_eq {J : Ideal R} (hJ : J ≠ 0)
    (S : Finset (HeightOneSpectrum R))
    (hS : ∀ P ∉ S, (Associates.mk P.asIdeal).count (Associates.mk J).factors = 0) :
    (∏ P : S, P.val.asIdeal ^ (Associates.mk P.val.asIdeal).count (Associates.mk J).factors) =
      J := by
  calc
    _ = ∏ P ∈ S, P.asIdeal ^ (Associates.mk P.asIdeal).count (Associates.mk J).factors :=
      Finset.prod_coe_sort _ _
    _ = J := (finprod_eq_finsetProd_of_mulSupport_subset _ (by
      intro P hP
      by_contra hn
      exact hP (by simp [hS P hn]))).symm.trans
        (Ideal.finprod_heightOneSpectrum_factorization hJ)

/-- **A nonzero ideal is the product of prime powers over the primes dividing it.** If `S` is the
set of height-one primes dividing a nonzero ideal `I`, then `I = ∏_{𝔭 ∈ S} 𝔭 ^ e 𝔭` with every
exponent nonzero. This is Mathlib's `Ideal.finprod_heightOneSpectrum_factorization` as a product
over a prescribed `Finset` of primes. -/
theorem exists_prod_asIdeal_pow_eq {I : Ideal R} (hI : I ≠ 0) {S : Finset (HeightOneSpectrum R)}
    (hS : ∀ v, v ∈ S ↔ v.asIdeal ∣ I) :
    ∃ e : HeightOneSpectrum R → ℕ, (∀ v ∈ S, e v ≠ 0) ∧ ∏ v ∈ S, v.asIdeal ^ e v = I := by
  let e : HeightOneSpectrum R → ℕ := fun v ↦
    (Associates.mk v.asIdeal).count (Associates.mk I).factors
  have he (v : HeightOneSpectrum R) : e v ≠ 0 ↔ v ∈ S := by
    rw [hS, Associates.count_ne_zero_iff_dvd hI v.irreducible]
  refine ⟨e, fun v ↦ (he v).mpr, ?_⟩
  exact (Finset.prod_coe_sort S (fun v ↦ v.asIdeal ^ e v)).symm.trans
    (prod_asIdeal_pow_count_eq hI S (fun v hv ↦ not_ne_iff.mp ((he v).not.mpr hv)))

end Ideal

namespace FractionalIdeal

open IsDedekindDomain

open scoped nonZeroDivisors

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- **A prime-indexed family of powers with the multiplicities of a fractional ideal as exponents
has finite multiplicative support.** Only finitely many primes occur in a fractional ideal, so
only finitely many exponents are nonzero, whatever `DivInvMonoid` the bases live in. -/
lemma hasFiniteMulSupport_zpow_count {G : Type*} [DivInvMonoid G] (I : FractionalIdeal R⁰ K)
    (f : HeightOneSpectrum R → G) :
    Function.HasFiniteMulSupport fun v : HeightOneSpectrum R ↦ f v ^ count K v I := by
  refine (Filter.eventually_cofinite.mp (finite_factors I)).subset fun v hv hc ↦ ?_
  exact hv (by simp only [hc, zpow_zero])

/-- Unique factorization of an invertible fractional ideal as a product of prime powers. -/
lemma finprod_unitOfPrime_zpow_count (I : (FractionalIdeal R⁰ K)ˣ) :
    I = ∏ᶠ v : HeightOneSpectrum R,
      v.unitOfPrime K ^ count K v (I : FractionalIdeal R⁰ K) := by
  refine Units.ext ?_
  -- Push the coercion to fractional ideals through the product. Only the right-hand side is
  -- rewritten, since `count` also contains a coercion of `I`.
  conv_rhs => rw [← Units.coeHom_apply,
    MonoidHom.map_finprod _ (hasFiniteMulSupport_zpow_count _ _)]
  simp only [Units.coeHom_apply, Units.val_zpow_eq_zpow_val, HeightOneSpectrum.coe_unitOfPrime]
  exact (finprod_heightOneSpectrum_factorization' (K := K)
    (I := (I : FractionalIdeal R⁰ K)) (Units.ne_zero I)).symm

/-- Invertible fractional ideals are equal if their multiplicities agree at every prime. -/
lemma units_ext_count {I J : (FractionalIdeal R⁰ K)ˣ}
    (h : ∀ v, count K v (I : FractionalIdeal R⁰ K) = count K v (J : FractionalIdeal R⁰ K)) :
    I = J := by
  calc
    I = ∏ᶠ v : HeightOneSpectrum R,
        v.unitOfPrime K ^ count K v (I : FractionalIdeal R⁰ K) :=
      finprod_unitOfPrime_zpow_count I
    _ = ∏ᶠ v : HeightOneSpectrum R,
        v.unitOfPrime K ^ count K v (J : FractionalIdeal R⁰ K) :=
      finprod_congr fun v ↦ congrArg (fun n : ℤ ↦ v.unitOfPrime K ^ n) (h v)
    _ = J := (finprod_unitOfPrime_zpow_count J).symm

/-- **An invertible fractional ideal whose multiplicities vanish outside `T` lies in the subgroup
generated by the primes of `T`.** -/
lemma mem_closure_unitOfPrime_of_count_eq_zero {T : Set (HeightOneSpectrum R)}
    {I : (FractionalIdeal R⁰ K)ˣ} (h : ∀ v ∉ T, count K v (I : FractionalIdeal R⁰ K) = 0) :
    I ∈ Subgroup.closure ((fun v : HeightOneSpectrum R ↦ v.unitOfPrime K) '' T) := by
  classical
  have hfin := hasFiniteMulSupport_zpow_count (I : FractionalIdeal R⁰ K) (·.unitOfPrime K)
  rw [finprod_unitOfPrime_zpow_count I,
    finprod_eq_prod_of_mulSupport_toFinset_subset _ hfin subset_rfl]
  refine Subgroup.prod_mem _ fun v hv ↦
    Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_image_of_mem _ ?_)) _
  by_contra hvT
  exact hfin.mem_toFinset.mp hv (by simp only [h v hvT, zpow_zero])

/-- The multiplicity of a prime `v` in a nonzero integral ideal `I` vanishes exactly when `v` does
not divide `I`. -/
theorem count_coeIdeal_eq_zero_iff {v : HeightOneSpectrum R} {I : Ideal R} (hI : I ≠ 0) :
    count K v (I : FractionalIdeal R⁰ K) = 0 ↔ ¬v.asIdeal ∣ I := by
  classical
  rw [count_coeIdeal K v hI, Nat.cast_eq_zero, ← Associates.count_ne_zero_iff_dvd hI v.irreducible,
    not_not]

/-- **The multiplicity of a quotient of nonzero fractional ideals is the difference of the
multiplicities.** Mathlib's `count` API has `count_mul`, `count_inv`, `count_pow` and `count_zpow`
but no division form. -/
theorem count_div {A : Type*} [CommRing A] [IsDedekindDomain A] (K : Type*) [Field K] [Algebra A K]
    [IsFractionRing A K] (w : HeightOneSpectrum A) {I J : FractionalIdeal A⁰ K} (hI : I ≠ 0)
    (hJ : J ≠ 0) : count K w (I / J) = count K w I - count K w J := by
  rw [div_eq_mul_inv, count_mul K w hI (inv_ne_zero hJ), count_inv]
  ring

/-- The multiplicity of `x / y` is the difference of the multiplicities of `x` and `y`, for nonzero
`x` and `y`: `count_div` read on principal fractional ideals. -/
theorem count_spanSingleton_div {A : Type*} [CommRing A] [IsDedekindDomain A] (K : Type*) [Field K]
    [Algebra A K] [IsFractionRing A K] (w : HeightOneSpectrum A) {x y : K} (hx : x ≠ 0)
    (hy : y ≠ 0) :
    count K w (spanSingleton A⁰ (x / y)) =
      count K w (spanSingleton A⁰ x) - count K w (spanSingleton A⁰ y) := by
  rw [← spanSingleton_div_spanSingleton, count_div K w (spanSingleton_ne_zero_iff.mpr hx)
    (spanSingleton_ne_zero_iff.mpr hy)]

section PrincipalIdeal

variable {A : Type*} [CommRing A] [IsDedekindDomain A] (K : Type*) [Field K] [Algebra A K]
  [IsFractionRing A K]

/-- **The multiplicity of the principal fractional ideal generated by an element of `A` is the
sign-flipped logarithm of its integer valuation.** For `r = 0` both sides are `0`. -/
theorem count_spanSingleton_algebraMap_eq_neg_log_intValuation (v : HeightOneSpectrum A) (r : A) :
    count K v (spanSingleton A⁰ (algebraMap A K r)) = -WithZero.log (v.intValuation r) := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp [count_zero]
  have hspan : (Ideal.span {r} : Ideal A) ≠ 0 := by
    simpa [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] using hr
  rw [← coeIdeal_span_singleton (S := A⁰) (P := K) r, count_coeIdeal K v hspan,
    v.intValuation_if_neg hr, WithZero.log_exp]
  ring

/-- **The multiplicity of a principal fractional ideal is the sign-flipped logarithm of the
valuation.** Stated at the multiplicative-units level `u : Kˣ`, matching Mathlib's
`toPrincipalIdeal A K : Kˣ →* _`. -/
theorem count_toPrincipalIdeal_eq_neg_log_valuation (v : HeightOneSpectrum A) (u : Kˣ) :
    count K v (toPrincipalIdeal A K u : FractionalIdeal A⁰ K) =
      -WithZero.log (v.valuation K (u : K)) := by
  obtain ⟨n, d, hnd⟩ := IsLocalization.exists_mk'_eq A⁰ (u : K)
  have hn : n ≠ 0 := by
    intro hn
    apply u.ne_zero
    rw [← hnd, hn, IsFractionRing.mk'_eq_div, map_zero, zero_div]
  have hd : (d : A) ≠ 0 := nonZeroDivisors.ne_zero d.property
  have hval : v.valuation K (u : K) = v.intValuation n / v.intValuation (d : A) :=
    hnd ▸ v.valuation_of_mk'
  rw [hval, coe_toPrincipalIdeal, ← hnd, IsFractionRing.mk'_eq_div,
    count_spanSingleton_div K v ((not_congr IsFractionRing.to_map_eq_zero_iff).mpr hn)
      ((not_congr IsFractionRing.to_map_eq_zero_iff).mpr hd),
    count_spanSingleton_algebraMap_eq_neg_log_intValuation K v n,
    count_spanSingleton_algebraMap_eq_neg_log_intValuation K v (d : A),
    WithZero.log_div (v.intValuation_ne_zero n hn) (v.intValuation_ne_zero (d : A) hd)]
  ring

end PrincipalIdeal

end FractionalIdeal

namespace IsDedekindDomain.HeightOneSpectrum

open scoped nonZeroDivisors

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

end IsDedekindDomain.HeightOneSpectrum

end
