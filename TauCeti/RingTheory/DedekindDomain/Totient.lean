/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `Module.IsUnimodular` occurs in the statement of the count of unimodular vectors.

public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.LinearAlgebra.Unimodular
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.LinearAlgebra.Unimodular
import TauCeti.RingTheory.DedekindDomain.Factorization
import TauCeti.RingTheory.Ideal.Quotient.Totient
public import Backport.Patch.Mathlib.RingTheory.DedekindDomain.Factorization
public import Backport.Patch.Mathlib.RingTheory.Ideal.Norm.AbsNorm


/-!
For an ideal `I` of an infinite Dedekind domain `R` whose quotient `R ⧸ I` is finite, this file
counts the units of `R ⧸ I` in terms of the absolute norm `N = Ideal.absNorm`:
`#(R ⧸ I)ˣ = N I · ∏_{𝔭 ∣ I} (1 - (N 𝔭)⁻¹)`, the product running over the height-one primes
dividing `I`. For `R = ℤ` this is Euler's product formula for the totient. More generally, the
unimodular vectors of `(R ⧸ I)ⁿ`, which for `n = 1` are the units, number
`N I ^ n · ∏_{𝔭 ∣ I} (1 - (N 𝔭)⁻ⁿ)`; for `n = 2` this is Jordan's totient `J₂` of `I`, the index of
the congruence level `K₁(I)` in `GL₂(R)`.

The set of primes dividing `I` is passed as a `Finset` `S` together with the characterisation
`∀ v, v ∈ S ↔ v.asIdeal ∣ I`, so that any concrete description of the prime divisors of `I` can
be used directly.

The computation is local: by the Chinese remainder theorem `(R ⧸ I)ˣ` splits into the units of the
quotients `R ⧸ 𝔭 ^ e`, which are counted by `Ideal.card_units_quotient_pow_mul_card_quotient`
for a maximal ideal of an arbitrary commutative ring, and the unimodular vectors split in the same
way (`Ideal.card_isUnimodular_quotient_pow_mul_card_quotient_pow`).

* `Ideal.card_units_quotient_mul_prod_absNorm`: `#(R ⧸ I)ˣ · ∏_{𝔭 ∈ S} N 𝔭 = N I · ∏_{𝔭 ∈ S}
  (N 𝔭 - 1)` in `ℕ`, the analogue of `Nat.totient_mul_prod_primeFactors`.
* `Ideal.card_units_quotient_eq_absNorm_mul_prod`: `#(R ⧸ I)ˣ = N I · ∏_{𝔭 ∈ S} (1 - (N 𝔭)⁻¹)`
  in any field of characteristic zero, the analogue of `Nat.totient_eq_mul_prod_factors`.
* `Ideal.card_isUnimodular_quotient_mul_prod_absNorm_pow`: `#{v ∈ (R ⧸ I)ⁿ unimodular} ·
  ∏_{𝔭 ∈ S} N 𝔭 ^ n = N I ^ n · ∏_{𝔭 ∈ S} (N 𝔭 ^ n - 1)` in `ℕ`.
-/

public section

open IsDedekindDomain

namespace Ideal

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Infinite R]

private theorem card_units_quotient_mul_prod_absNorm_of_prod_eq (I : Ideal R)
    {S : Finset (HeightOneSpectrum R)} {e : HeightOneSpectrum R → ℕ} (he : ∀ v ∈ S, e v ≠ 0)
    (hprod : ∏ v ∈ S, v.asIdeal ^ e v = I) : Nat.card (R ⧸ I)ˣ * ∏ v ∈ S, absNorm v.asIdeal =
      absNorm I * ∏ v ∈ S, (absNorm v.asIdeal - 1) := by
  let φ := HeightOneSpectrum.quotientEquivPiOfProdEq I (fun v : S ↦ (v : HeightOneSpectrum R))
    (fun v ↦ e v) Subtype.coe_injective.pairwise_ne ((Finset.prod_coe_sort S _).trans hprod)
  rw [Nat.card_congr ((Units.mapEquiv φ.toMulEquiv).trans MulEquiv.piUnits).toEquiv, Nat.card_pi,
    Finset.prod_coe_sort S fun v ↦ Nat.card (R ⧸ v.asIdeal ^ e v)ˣ, ← hprod, map_prod,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  simpa only [absNorm_eq_natCard] using
    card_units_quotient_pow_mul_card_quotient v.asIdeal (he v hv)

/-- **Euler's totient for ideals**, multiplicative form: if `S` is the set of height-one primes
dividing `I` and `R ⧸ I` is finite, then `#(R ⧸ I)ˣ · ∏_{𝔭 ∈ S} N 𝔭 = N I · ∏_{𝔭 ∈ S} (N 𝔭 - 1)`.
This is the analogue of `Nat.totient_mul_prod_primeFactors`; for the form with the factors
`1 - (N 𝔭)⁻¹` in a field, see `Ideal.card_units_quotient_eq_absNorm_mul_prod`. -/
theorem card_units_quotient_mul_prod_absNorm (I : Ideal R) [Finite (R ⧸ I)]
    {S : Finset (HeightOneSpectrum R)} (hS : ∀ v, v ∈ S ↔ v.asIdeal ∣ I) :
    Nat.card (R ⧸ I)ˣ * ∏ v ∈ S, absNorm v.asIdeal =
      absNorm I * ∏ v ∈ S, (absNorm v.asIdeal - 1) := by
  obtain ⟨e, he, hprod⟩ :=
    exists_prod_asIdeal_pow_eq (fun h ↦ (absNorm_ne_zero_iff I).mpr ‹_› (by rw [h, map_zero])) hS
  exact card_units_quotient_mul_prod_absNorm_of_prod_eq I he hprod

end Ideal
