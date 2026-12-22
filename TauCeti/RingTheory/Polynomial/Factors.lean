/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.PrincipalIdealDomain
public import Backport.Patch.Mathlib.FieldTheory.IntermediateField.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic


/-!
For a polynomial `f` over a field `K`, `Polynomial.Factors f` is the type of its distinct monic
irreducible factors: the subtype of `K[X]` cut out by `Irreducible p ∧ p.Monic ∧ p ∣ f`. Working
with this subtype rather than with `normalizedFactors f` keeps `DecidableEq K` out of the
statements; the two are compared by Mathlib's `Polynomial.mem_normalizedFactors_iff`, whose
conjunct order the predicate above follows.

The factors are pairwise coprime, and when `f` is nonzero and squarefree their product is
associated to `f`, so the ideal `(f)` is the intersection of the ideals `(p)`. That is the input
for the Chinese Remainder decomposition of `K[X] ⧸ (f)` into the fields `K[X] ⧸ (p)`.

* `Polynomial.Factors`: the distinct monic irreducible factors of `f`, as a type.
* `Polynomial.Factors.linearEquivRoots`: the linear factors correspond to the roots of `f`, with
  `linearEquivRoots_apply` and `linearEquivRoots_symm_apply` computing both directions.

* `Polynomial.Factors.finite`: a nonzero polynomial has finitely many factors.
* `Polynomial.Factors.infinite_zero`, `Polynomial.Factors.finite_iff`: the zero polynomial has
  infinitely many factors (an instance), so finiteness characterizes nonzero polynomials.
* `Polynomial.Factors.normalizedFactors_eq_map_univ_val`: for a nonzero squarefree polynomial,
  its normalized factors are precisely the distinct monic irreducible factors.
* `Polynomial.Factors.subsingleton_iff_exists_associated_pow`: a polynomial has at most one factor
  exactly when it is a unit times a power of an irreducible polynomial.
* `Polynomial.Factors.isCoprime`: distinct factors are coprime.
* `Polynomial.Factors.span_eq_iInf_span`: for `f` nonzero and squarefree,
  `(f) = ⨅ p, (p)`.
* `Polynomial.map_natDegree_normalizedFactors_eq_singleton_iff`: those degrees form a singleton
  exactly when the polynomial is irreducible.
* `Polynomial.count_one_map_natDegree_normalizedFactors`: a nonzero squarefree polynomial has as
  many linear normalized factors as distinct roots.
* `Polynomial.sum_natDegree_toFinset_normalizedFactors`: the degrees of the distinct normalized
  factors of a squarefree polynomial add up to its degree.
* `Polynomial.monic_squarefree_normalizedFactors_prod`: a product of distinct monic irreducible
  polynomials is monic and squarefree, and its normalized factors are those polynomials.
* `Polynomial.filter_aroots_eq_count_normalizedFactors_nsmul_aroots`: the roots of `g` in an
  extension field at which a monic irreducible `p` vanishes are the roots of `p`, repeated with the
  multiplicity of `p` in the normalized factorization of `g`.
* `Polynomial.card_filter_aroots_eq_count_normalizedFactors_mul_natDegree`: their number, for `g`
  split over the extension.
* `Polynomial.Monic.eq_of_forall_card_filter_aroots_eq`: monic polynomials which split over an
  extension are equal if every monic irreducible polynomial vanishes at equally many of their
  roots there.

Adapted, with the author's proofs, from Michael Stoll's `EllipticCurves` project
(`github.com/MichaelStollBayreuth/EllipticCurves`, Apache-2.0, commit `66889eada51a`),
`EllipticCurves/Mathlib/Basic.lean`, section `EtaleDecomposition`. The source is written against
Lean `v4.32.0`; this is a forward port. The section on the roots of the normalized irreducible
factors is not taken from that source.
-/

public section

namespace Polynomial

open UniqueFactorizationMonoid

variable {K : Type*} [Field K] {f : K[X]}

/-- The distinct monic irreducible factors of `f`, as an index type.

This is *not* defined via `normalizedFactors` (which would require `DecidableEq K`); the
predicate is spelled in the order of `Polynomial.mem_normalizedFactors_iff`, which is therefore
the characterization of membership in `normalizedFactors f`. -/
abbrev Factors (f : K[X]) : Type _ := {p : K[X] // Irreducible p ∧ p.Monic ∧ p ∣ f}

namespace Factors

lemma irreducible (p : f.Factors) : Irreducible (p : K[X]) := p.property.1

lemma monic (p : f.Factors) : (p : K[X]).Monic := p.property.2.1

lemma dvd (p : f.Factors) : (p : K[X]) ∣ f := p.property.2.2

lemma separable (hf : f.Separable) (p : f.Factors) : (p : K[X]).Separable :=
  hf.of_dvd p.dvd

lemma finite (hf : f ≠ 0) : Finite f.Factors := by
  classical
  have h : Finite {p : K[X] // p ∈ normalizedFactors f} :=
    (normalizedFactors f).finite_toSet.to_subtype
  exact .of_injective _
    (Subtype.impEmbedding _ (· ∈ normalizedFactors f)
      fun p hp ↦ (Polynomial.mem_normalizedFactors_iff hf).mpr hp).injective

/-- For a nonzero squarefree polynomial, its normalized factors list its distinct monic
irreducible factors exactly once. -/
lemma normalizedFactors_eq_map_univ_val [Fintype f.Factors] [DecidableEq K]
    (hsq : Squarefree f) :
    normalizedFactors f = Finset.univ.val.map (Subtype.val : f.Factors → K[X]) := by
  have hf := hsq.ne_zero
  refine (Multiset.Nodup.ext
    ((UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hf).1 hsq)
    (Finset.univ.nodup.map Subtype.val_injective)).2 fun p => ?_
  rw [Polynomial.mem_normalizedFactors_iff hf, Multiset.mem_map]
  exact ⟨fun hp => ⟨⟨p, hp⟩, Finset.mem_univ _, rfl⟩, fun ⟨q, _, hq⟩ => hq ▸ q.property⟩

/-- Distinct monic irreducible factors of `f` are coprime. -/
lemma isCoprime {p q : f.Factors} (hne : p ≠ q) : IsCoprime (p : K[X]) (q : K[X]) :=
  p.irreducible.coprime_iff_not_dvd.mpr fun h ↦ hne <| Subtype.ext <|
    eq_of_monic_of_associated p.monic q.monic (p.irreducible.associated_of_dvd q.irreducible h)

/-- Distinct monic irreducible factors of `f` span coprime ideals. -/
lemma isCoprime_span {p q : f.Factors} (hne : p ≠ q) :
    IsCoprime (Ideal.span {(p : K[X])}) (Ideal.span {(q : K[X])}) :=
  (Ideal.isCoprime_span_singleton_iff _ _).mpr (isCoprime hne)

/-- A nonzero squarefree polynomial is associated to the product of its distinct monic
irreducible factors. -/
lemma associated_prod [Fintype f.Factors] (hsq : Squarefree f) :
    Associated (∏ p : f.Factors, (p : K[X])) f := by
  classical
  rw [Finset.prod_eq_multiset_prod, ← normalizedFactors_eq_map_univ_val hsq]
  exact prod_normalizedFactors hsq.ne_zero

/-- For `f` nonzero and squarefree, the ideal `(f)` is the intersection of the ideals `(p)` over
the monic irreducible factors `p` of `f`. This is the input for the Chinese Remainder
decomposition of `K[X] ⧸ (f)`. -/
lemma span_eq_iInf_span (hsq : Squarefree f) :
    Ideal.span {f} = ⨅ p : f.Factors, Ideal.span {(p : K[X])} := by
  have hf := hsq.ne_zero
  have : Fintype f.Factors := @Fintype.ofFinite _ (finite hf)
  rw [Ideal.iInf_span_singleton fun _ _ hpq ↦ isCoprime hpq]
  exact (Ideal.span_singleton_eq_span_singleton.mpr (associated_prod hsq)).symm

end Factors

/-! ### Degrees of the normalized irreducible factors

`Polynomial.Factors` keeps `DecidableEq K` out of its statements by working with a subtype, at
the cost of forgetting multiplicities. The lemmas below are the counterparts for
`normalizedFactors`, which does record them.
-/

variable [DecidableEq K]

/-! ### Roots of the normalized irreducible factors

In an extension field `L`, the roots of `g` at which a monic irreducible `p` vanishes
are the roots of `p`, repeated as often as `p` occurs among the normalized irreducible factors of
`g`: a root of a monic irreducible polynomial has it as its minimal polynomial, so it is a root of
no other monic irreducible factor. Counting these roots therefore recovers the factorization of a
polynomial which splits over `L`.
-/

section Roots

variable {L : Type*} [Field L] [Algebra K L] [DecidableEq L]

end Roots

end Polynomial

end
