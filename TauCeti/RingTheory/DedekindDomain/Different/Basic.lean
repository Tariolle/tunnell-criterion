/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Backport.Patch.Mathlib.RingTheory.DedekindDomain.Different
public import Backport.Patch.Mathlib.RingTheory.DedekindDomain.Factorization


/-!
This file supplies general lemmas about trace-dual fractional ideals. The coercion result connects
the fractional-ideal and submodule trace duals, allowing submodule results such as localization to
be transferred to fractional ideals. The elementwise descriptions of the trace dual of `S` and of
the different ideal, each as the inverse of the other, are what read the different off valuations
and transport it along automorphisms and compatible ring equivalences. The different of the identity
extension is the unit ideal, which is used to compute the relative discriminant of the identity
extension. The trace criterion `TauCeti.dvd_differentIdeal_iff_forall_intTrace_mem` decides when an
`I * Q = p · B` divides the different ideal of an extension of Dedekind domains.
The multiplicity lemmas express divisibility by powers of an ideal and Dedekind's universal
`e - 1` bound as bounds on the different exponent.
For finite separable fraction-field extensions, the different is nonzero. When it is principal,
membership in the trace dual is tested by multiplication by a generator, and division by that
generator identifies `S` with its trace dual. This equivalence feeds the length computation of
the complementary-module quotient. Whenever compatible ring homomorphisms `S →+* S'` and
`L →+* L'` transport the submodule trace dual of `S / R` to a generating set of that of `S' / R'`,
extending the fractional-ideal trace dual and the different ideal along `S →+* S'` yields those of
`S' / R'`. Finally, `FractionalIdeal.dualEquiv` packages `FractionalIdeal.dual` as an involutive
permutation of the invertible fractional ideals, and
`FractionalIdeal.trace_mem_range_of_mem_dual_one` records that an element of the trace dual of one
has its trace in the base ring, and `FractionalIdeal.count_dual_one_eq_neg_count_differentIdeal`
that its `v`-adic order is minus that of the different.
-/

public section

open Module

open scoped nonZeroDivisors

namespace TauCeti

section Multiplicity

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

variable (A : Type*) {B : Type*} [CommRing A] [CommRing B] [Algebra A B]
variable [IsDedekindDomain A] [IsDedekindDomain B] [Module.IsTorsionFree A B] [Module.Finite A B]
variable [Algebra.IsSeparable (FractionRing A) (FractionRing B)]

/-- The characteristic property of the multiplicity of a proper ideal `P` of `B` in the different
ideal, such as the different exponent at a prime: `P ^ n` divides the different ideal exactly when
`n` is at most that multiplicity. -/
theorem pow_dvd_differentIdeal_iff_le_multiplicity {P : Ideal B} (hP : P ≠ ⊤) {n : ℕ} :
    P ^ n ∣ differentIdeal A B ↔ n ≤ multiplicity P (differentIdeal A B) :=
  (FiniteMultiplicity.of_not_isUnit (mt Ideal.isUnit_iff.mp hP)
    differentIdeal_ne_bot).pow_dvd_iff_le_multiplicity

/-- **Dedekind's different theorem, first part, as a bound on the exponent**: the multiplicity of
a prime `P` of `B` in the different ideal is at least `e - 1`, where `e` is the ramification index
of `P` over `A`. -/
theorem ramificationIdx_sub_one_le_multiplicity_differentIdeal (P : Ideal B) [P.IsPrime] :
    P.ramificationIdx A - 1 ≤ multiplicity P (differentIdeal A B) := by
  by_cases hp : P.under A = ⊥
  · simp [Ideal.eq_bot_of_under_eq_bot hp]
  have := (Ideal.IsPrime.under A P).isMaximal hp
  rw [← pow_dvd_differentIdeal_iff_le_multiplicity A Ideal.IsPrime.ne_top',
    ← Ideal.ramificationIdx'_eq_ramificationIdx (P.under A) P hp]
  exact pow_sub_one_dvd_differentIdeal A P _ hp
    (Ideal.dvd_iff_le.mpr (Ideal.le_pow_ramificationIdx' (p := P.under A) (P := P)))

end Multiplicity

universe uR uS uK uL

variable {R : Type uR} {S : Type uS} {K : Type uK} {L : Type uL}
variable [CommRing R] [CommRing S] [Field K] [Field L]
variable [Algebra R S] [Algebra R K] [Algebra K L] [Algebra R L] [Algebra S L]
variable [IsScalarTower R K L] [IsScalarTower R S L]
variable [IsDomain R]
variable [IsFractionRing R K] [IsFractionRing S L]
variable [IsIntegrallyClosed R] [IsIntegralClosure S R L]
variable [FiniteDimensional K L] [Algebra.IsSeparable K L]

namespace FractionalIdeal

end FractionalIdeal

omit [IsFractionRing S L] in
/-- **The trace dual of `S` is the inverse of the different ideal, elementwise**: an element of
`L` has integral traces against `S` exactly when it multiplies the different ideal of `S / R`
into `S`. -/
theorem mem_traceDual_one_iff_forall_mem_differentIdeal [IsDedekindDomain S]
    [IsTorsionFree R S] {x : L} :
    x ∈ Submodule.traceDual R K (1 : Submodule S L) ↔
      ∀ y ∈ differentIdeal R S, x * algebraMap S L y ∈ (1 : Submodule S L) := by
  have := IsIntegralClosure.isFractionRing_of_finite_extension R K L S
  rw [← FractionalIdeal.coe_dual_one (A := R) (K := K),
    FractionalIdeal.mem_coe,
    ← inv_inv (FractionalIdeal.dual R K _),
    FractionalIdeal.mem_inv_iff (inv_ne_zero (FractionalIdeal.dual_ne_zero R K one_ne_zero)),
    ← coeIdeal_differentIdeal (A := R) (K := K) (L := L)]
  refine ⟨fun h y hy ↦ ?_, fun h w hw ↦ ?_⟩
  · exact Submodule.mem_one.mpr
      ((FractionalIdeal.mem_one_iff _).mp (h _ (FractionalIdeal.mem_coeIdeal_of_mem _ hy)))
  · obtain ⟨y, hy, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hw
    exact (FractionalIdeal.mem_one_iff _).mpr (Submodule.mem_one.mp (h y hy))


section Extension

variable {R' S' K' L' : Type*}
variable [CommRing R'] [CommRing S'] [Field K'] [Field L']
variable [Algebra R' S'] [Algebra R' K'] [Algebra K' L'] [Algebra R' L'] [Algebra S' L']
variable [IsScalarTower R' K' L'] [IsScalarTower R' S' L']
variable [IsDomain R'] [IsFractionRing R' K'] [IsFractionRing S' L']
variable [IsIntegrallyClosed R'] [IsIntegralClosure S' R' L']
variable [FiniteDimensional K' L'] [Algebra.IsSeparable K' L']

end Extension

section TraceCriterion

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

variable (A : Type*) {B : Type*} [CommRing A] [CommRing B] [Algebra A B]
variable [IsDedekindDomain A] [IsDedekindDomain B] [Module.IsTorsionFree A B] [Module.Finite A B]

/-- **The trace criterion for divisibility of the different ideal.** If `I * Q = p · B` for a
nonzero ideal `p` of `A`, then `I` divides `differentIdeal A B` exactly when the integral trace
carries the complement `Q` into `p`.

This upgrades Mathlib's one-way `not_dvd_differentIdeal_of_intTrace_notMem` to an equivalence.
The converse direction adapts the argument that Mathlib runs inline in
`pow_sub_one_dvd_differentIdeal_aux` and `dvd_differentIdeal_of_not_isSeparable`
(`Mathlib/RingTheory/DedekindDomain/Different.lean`, Andrew Yang). -/
theorem dvd_differentIdeal_iff_forall_intTrace_mem
    [Algebra.IsSeparable (FractionRing A) (FractionRing B)]
    {p : Ideal A} (hp : p ≠ ⊥) (I Q : Ideal B) (hIQ : I * Q = Ideal.map (algebraMap A B) p) :
    I ∣ differentIdeal A B ↔ ∀ x ∈ Q, Algebra.intTrace A B x ∈ p := by
  refine ⟨fun hdvd x hx ↦ ?_, fun htr ↦ ?_⟩
  · by_contra hx'
    exact not_dvd_differentIdeal_of_intTrace_notMem A I Q hIQ x hx hx' hdvd
  let K := FractionRing A
  let L := FractionRing B
  have hp' : Ideal.map (algebraMap A B) p ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective A B)).not.mpr hp
  have hQ : Q ≠ ⊥ := fun h ↦ hp' (by rw [← hIQ, h, Ideal.mul_bot])
  have hI : I ≠ ⊥ := fun h ↦ hp' (by rw [← hIQ, h, Ideal.bot_mul])
  -- `I⁻¹ = Q / p · B` as fractional ideals of `B`
  have hIinv : ((I : FractionalIdeal B⁰ L))⁻¹ = Q / p.map (algebraMap A B) := by
    apply inv_involutive.injective
    simp only [← hIQ, FractionalIdeal.coeIdeal_mul, inv_div, mul_div_assoc]
    rw [div_self (by simpa), mul_one, inv_inv]
  rw [Ideal.dvd_iff_le, differentialIdeal_le_iff (K := K) (L := L) hI, hIinv,
    Submodule.map_le_iff_le_comap]
  intro x hx
  rw [Submodule.restrictScalars_mem, FractionalIdeal.mem_coe,
    FractionalIdeal.mem_div_iff_of_ne_zero (by simpa using hp')] at hx
  rw [Submodule.mem_comap, LinearMap.coe_restrictScalars, ← FractionalIdeal.coe_one,
    ← div_self (G₀ := FractionalIdeal A⁰ K) (a := p) (by simpa using hp),
    FractionalIdeal.mem_coe, FractionalIdeal.mem_div_iff_of_ne_zero (by simpa using hp)]
  simp only [FractionalIdeal.mem_coeIdeal, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂] at hx
  intro y hy'
  obtain ⟨y, hy, rfl : algebraMap A K _ = _⟩ := (FractionalIdeal.mem_coeIdeal _).mp hy'
  obtain ⟨z, hz, hz'⟩ := hx _ (Ideal.mem_map_of_mem _ hy)
  have : Algebra.trace K L (algebraMap B L z) ∈ (p : FractionalIdeal A⁰ K) := by
    rw [← Algebra.algebraMap_intTrace (A := A)]
    exact ⟨Algebra.intTrace A B z, htr z hz, rfl⟩
  rwa [mul_comm, ← smul_eq_mul, ← map_smul, Algebra.smul_def, mul_comm,
    ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply A B L, ← hz']

end TraceCriterion

variable {D : Type*} [CommRing D] [IsDedekindDomain D]

end TauCeti

namespace RingEquiv

variable {A₁ K₁ B₁ L₁ A₂ K₂ B₂ L₂ : Type*}
  [CommRing A₁] [Field K₁] [CommRing B₁] [Field L₁]
  [Algebra A₁ K₁] [Algebra B₁ L₁] [Algebra A₁ B₁] [Algebra K₁ L₁] [Algebra A₁ L₁]
  [IsScalarTower A₁ K₁ L₁] [IsScalarTower A₁ B₁ L₁]
  [CommRing A₂] [Field K₂] [CommRing B₂] [Field L₂]
  [Algebra A₂ K₂] [Algebra B₂ L₂] [Algebra A₂ B₂] [Algebra K₂ L₂] [Algebra A₂ L₂]
  [IsScalarTower A₂ K₂ L₂] [IsScalarTower A₂ B₂ L₂]
  (eA : A₁ ≃+* A₂) (eK : K₁ ≃+* K₂) (eB : B₁ ≃+* B₂) (eL : L₁ ≃+* L₂)
  (hAK : ∀ a, eK (algebraMap A₁ K₁ a) = algebraMap A₂ K₂ (eA a))
  (hBL : ∀ b, eL (algebraMap B₁ L₁ b) = algebraMap B₂ L₂ (eB b))
  (hKL : (algebraMap K₂ L₂).comp eK.toRingHom = eL.toRingHom.comp (algebraMap K₁ L₁))

variable [IsDomain A₁] [IsIntegrallyClosed A₁] [IsDedekindDomain B₁] [IsFractionRing A₁ K₁]
  [Module.IsTorsionFree A₁ B₁] [IsIntegralClosure B₁ A₁ L₁] [FiniteDimensional K₁ L₁]
  [Algebra.IsSeparable K₁ L₁]
  [IsDomain A₂] [IsIntegrallyClosed A₂] [IsDedekindDomain B₂] [IsFractionRing A₂ K₂]
  [Module.IsTorsionFree A₂ B₂] [IsIntegralClosure B₂ A₂ L₂] [FiniteDimensional K₂ L₂]
  [Algebra.IsSeparable K₂ L₂]

end RingEquiv

namespace FractionalIdeal

variable (R K : Type*) {S L : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
  [Field K] [Algebra R K] [IsFractionRing R K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [Algebra.IsSeparable K L] [CommRing S] [IsDedekindDomain S] [Algebra R L] [Algebra R S]
  [Algebra S L] [IsScalarTower R K L] [IsScalarTower R S L] [IsFractionRing S L]
  [IsIntegralClosure S R L]

section DualEquiv

end DualEquiv

end FractionalIdeal

end
