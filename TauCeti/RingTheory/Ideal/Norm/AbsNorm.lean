/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.LinearAlgebra.Quotient.Pi
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.Algebra.CharP.Defs
import Mathlib.RingTheory.Finiteness.Defs
import TauCeti.LinearAlgebra.Pi
import TauCeti.Data.ZMod.Divisibility
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Data.ZMod.Basic
import TauCeti.RingTheory.Ideal.Operations
public import Backport.Patch.Mathlib.RingTheory.DedekindDomain.Factorization
public import Backport.Patch.Mathlib.RingTheory.Ideal.Norm.AbsNorm


/-!
Identifying two rings along an isomorphism identifies their ideals, and the absolute norm is
insensitive to that identification. In a Dedekind domain with finite quotients, the absolute
norm of a nonzero ideal stays nonzero when cast into characteristic zero. A proper ideal
contains no natural number prime to its absolute norm, and for any nonzero ideal of a Dedekind
domain its absolute norm factors as the product over all height-one primes of the residue
cardinality raised to the prime multiplicity. In a Dedekind domain that is infinite and finite
over `ℤ`, each prime factor of an ideal lies over a prime factor `p` of its absolute norm, with
multiplicity at most the exponent of `p` in the norm. Over `ℤ` itself, the absolute norm of the
ideal `(n)` is `|n|`.

The cardinality of the quotient of a submodule `p` by a submodule `N` of `p` is the index of the
image of `N` in `p`, as additive subgroups of the ambient module.
A submodule with finite quotient has nonzero index, and the index of the image of a submodule
under an injective linear map is its index times the index of the range; in particular a linear
equivalence preserves the index. Preimages under a surjective linear map keep the index, so a
linear equivalence matches the submodules of a given index. A left ideal contains its index, and
a ring isomorphism preserves the index of an ideal. Submodules of index `i` contain the multiples
of `i`, so counting them reduces to a quotient. Indices multiply in finite products, so when the
coordinate projections of a finite product are scalar actions, the submodules of index `i` are the
families of coordinate submodules with indices multiplying to `i`. The norm of a height-one prime
is the size of the residue field of its localisation. The nonzero ideals of a given norm form a
named finite set.

In a Dedekind domain that is free of finite rank over `ℤ`, congruent elements whose norms
have nonnegative product generate principal ideals with congruent absolute norms.

In a torsion-free module, the multiples of `a • s` have index `#(R ⧸ (a))` in the multiples of a
nonzero `s`, so the index `Submodule.cardQuot` is multiplicative along this chain.

* `Submodule.cardQuot_eq_relIndex_map_subtype`: for a submodule `N` of a submodule `p`,
  `#(p ⧸ N)` is the index of the image of `N` in `p`.
* `Submodule.cardQuot_comap_subtype`: the restriction of `N` to `p` has index the index of `N`
  in `p`.
* `Submodule.cardQuot_ne_zero`: a submodule with finite quotient has nonzero index.
* `Submodule.finite_quotient_of_cardQuot_ne_zero`: conversely, a submodule with nonzero index has
  finite quotient.
* `Submodule.cardQuot_map_of_injective`: for an injective linear map `f`,
  `#(N ⧸ f P) = #(M ⧸ P) * #(N ⧸ range f)`.
* `Submodule.cardQuot_map_equiv`: a linear equivalence preserves the index of a submodule.
* `Submodule.cardQuot_span_singleton_map_equiv`: in particular it preserves the index of a cyclic
  submodule, `#(N ⧸ R ∙ e x) = #(M ⧸ R ∙ x)`.
* `Submodule.cardQuot_comap_of_surjective`: preimages under a surjective linear map keep the
  index.
* `Submodule.subtypeCardQuotEquiv`: a linear equivalence matches the submodules of a given index,
  by images (`Submodule.coe_subtypeCardQuotEquiv_apply`) and preimages
  (`Submodule.coe_subtypeCardQuotEquiv_symm_apply`).
* `Submodule.span_natCast_smul_top_le_of_cardQuot_dvd`: a submodule contains the multiples of any
  natural number divisible by its index.
* `Submodule.subtypeCardQuotQuotientEquiv`: submodules of index `i` correspond to submodules of
  index `i` in the quotient by the multiples of `i`.
* `Submodule.finite_submodule_cardQuot_eq`: there are finitely many submodules of index `i` in a
  finitely generated module when the base ring modulo `i` is finite.
* `Submodule.cardQuot_pi`: the index of a product of submodules is the product of their indices.
* `Submodule.subtypeCardQuotPiEquiv`: through a linear equivalence with a finite product whose
  coordinate projections are scalar actions, submodules of index `i` correspond to families of
  coordinate submodules whose indices multiply to `i`.
* `Submodule.natCast_cardQuot_mem`: a left ideal of finite index contains its index.
* `Ideal.cardQuot_map_of_ringEquiv`: a ring isomorphism preserves the index of an ideal.
* `Ideal.absNorm_comap_of_ringEquiv`, `Ideal.absNorm_map_of_ringEquiv`: the absolute norm of an
  ideal is unchanged by transporting it along a ring isomorphism, in either direction.
* `Ideal.absNorm_map_of_ringEquiv_eq_natCard`: the absolute norm of an ideal transported from an
  arbitrary commutative ring is the cardinality of the original quotient.
* `Ideal.natCast_absNorm_ne_zero`, `IsDedekindDomain.HeightOneSpectrum.natCast_absNorm_ne_zero`:
  in a Dedekind domain with finite quotients, the absolute norm of a nonzero ideal, in particular
  of a height-one prime, stays nonzero when cast into characteristic zero.
* `Ideal.natCast_notMem_of_coprime_absNorm`: a natural number prime to the absolute norm of a
  proper ideal does not lie in it.
* `Ideal.finprod_pow_count_eq_absNorm`: for a nonzero ideal `J` of a Dedekind domain `R`, the
  absolute norm equals `∏ᶠ v, (#(R ⧸ v)) ^ count v J`.
* `Ideal.hasFiniteMulSupport_pow_count`: for a nonzero ideal `J`, every family `v ↦ f v ^ count v J`
  has finite multiplicative support.
* `Ideal.exists_mem_primesOverFinset_of_mem_normalizedFactors`,
  `Nat.Prime.count_normalizedFactors_le_factorization`: in a Dedekind domain that is infinite and
  finite over `ℤ`, a prime factor of an ideal `I` lies over a prime factor `p` of the norm of `I`,
  with multiplicity at most the exponent of `p` in the norm.
* `IsDedekindDomain.HeightOneSpectrum.absNorm_eq_natCard_residueField`: the norm of a
  height-one prime is the cardinality of the residue field of its localisation.
* `IsDedekindDomain.HeightOneSpectrum.finite_residueField`: this residue field is finite over a
  Dedekind domain with finite quotients.
* `IsDedekindDomain.HeightOneSpectrum.one_lt_absNorm`: in that case the norm is greater than one.
* `Ideal.absNormFiber`: the finite set of nonzero ideals of a given norm in a Dedekind domain with
  finite quotients, with membership `Ideal.mem_absNormFiber` and set coercion
  `Ideal.coe_absNormFiber`. The fibre at zero is empty and the fibre at one contains the unit ideal.
* `Int.absNorm_span_singleton`, `Int.absNorm_le_natAbs_of_dvd_span_singleton`: the absolute norm
  of the ideal `(n)` of `ℤ` is `|n|`, and that of an ideal dividing `(n)`, for `n ≠ 0`, is at most
  `|n|`.
* `Ideal.natCast_absNorm_span_singleton_eq_of_sub_mem`: congruent elements whose norms have
  nonnegative product generate ideals with absolute norms congruent modulo `m`.
* `Submodule.cardQuot_span_singleton_smul`: `#(M ⧸ R • (a • s)) = #(R ⧸ (a)) * #(M ⧸ R • s)` for
  `s ≠ 0` in a torsion-free module `M`.
-/

public section

namespace Submodule

end Submodule

namespace Ideal

end Ideal

namespace Ideal

variable {R R' : Type*} [CommRing R] [CommRing R'] [IsDedekindDomain R] [IsDedekindDomain R']

end Ideal

namespace Ideal

variable {S : Type*} [CommRing S] [IsDedekindDomain S] [Infinite S] [Module.Finite ℤ S]

end Ideal

namespace IsDedekindDomain.HeightOneSpectrum

end IsDedekindDomain.HeightOneSpectrum

namespace Int

end Int

section AbsNormCongruence

variable {S : Type*} [CommRing S] [Module.Free ℤ S] [Module.Finite ℤ S]
  [Infinite S] -- port: d13f23b7 `Ideal.absNorm` assumes it

/-- Coprimality of an ideal to the ideal generated by a natural number implies coprimality of
its absolute norm to that number. -/
theorem Ideal.absNorm_coprime_of_isCoprime_span_natCast [IsDedekindDomain S]
    {I : Ideal S} {n : ℕ} (hcop : IsCoprime I (Ideal.span {(n : S)})) :
    (Ideal.absNorm I).Coprime n := by
  by_contra h
  obtain ⟨p, hp, hpI, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  obtain ⟨P, hPmax, hPunder, hPI⟩ :=
    Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp I hpI
  have hIle : I ≤ P := Ideal.dvd_iff_le.mp hPI
  have hnmem : (n : S) ∈ P := by
    have hnunder : (n : ℤ) ∈ P.under ℤ := by
      rw [hPunder, Ideal.mem_span_singleton]
      exact_mod_cast hpn
    have hnmap : algebraMap ℤ S (n : ℤ) ∈ P := by
      rw [← Ideal.mem_under]
      exact hnunder
    simpa using hnmap
  have hnle : Ideal.span {(n : S)} ≤ P := by
    rw [Ideal.span_singleton_le_iff_mem]
    exact hnmem
  have htop : (⊤ : Ideal S) ≤ P := by
    rw [← hcop.sup_eq]
    exact sup_le hIle hnle
  exact hPmax.ne_top (top_unique htop)

end AbsNormCongruence

namespace Submodule

variable {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
  [Module.IsTorsionFree R M]

end Submodule

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

end IsDedekindDomain.HeightOneSpectrum

namespace Ideal

variable (R : Type*) [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]
  [Infinite R] -- port: d13f23b7 `Ideal.absNorm` assumes it

open scoped nonZeroDivisors

/-- The fibre of nonzero ideals of absolute norm `i` is finite. -/
theorem finite_absNormFiber (i : ℕ) : {J : (Ideal R)⁰ | absNorm (J : Ideal R) = i}.Finite := by
  have h : {I : Ideal R | absNorm I ≤ i}.Finite := by
    simpa [absNorm_apply] using Ring.HasFiniteQuotients.finite_cardQuot_le (S := R) i
  exact (h.subset fun _ h ↦ h.le : {I : Ideal R | absNorm I = i}.Finite).preimage
    Subtype.val_injective.injOn

/-- The finite set of nonzero ideals of absolute norm `i` in a Dedekind domain with finite
quotients. -/
noncomputable def absNormFiber (i : ℕ) : Finset (Ideal R)⁰ :=
  (finite_absNormFiber R i).toFinset

variable {R} in
/-- A nonzero ideal belongs to the fibre at `i` exactly when its absolute norm is `i`. -/
@[simp]
theorem mem_absNormFiber {i : ℕ} {J : (Ideal R)⁰} :
    J ∈ absNormFiber R i ↔ absNorm (J : Ideal R) = i := by
  simp [absNormFiber]

/-- The absolute-norm fibre, viewed as a set, is the preimage of `{i}` under the absolute norm. -/
theorem coe_absNormFiber (i : ℕ) :
    (absNormFiber R i : Set (Ideal R)⁰) = (fun J : (Ideal R)⁰ ↦ absNorm (J : Ideal R)) ⁻¹' {i} := by
  ext J
  simp

/-- The unit ideal is the unique nonzero ideal of absolute norm one. -/
@[simp]
theorem absNormFiber_one : absNormFiber R 1 = {1} := by
  ext J
  simp [absNorm_eq_one_iff, Subtype.ext_iff]

end Ideal
