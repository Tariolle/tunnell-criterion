/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Finite
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.NormCoeff
public import TauCeti.RingTheory.Ideal.Operations
public import Backport.Patch.Mathlib.RingTheory.FractionalIdeal.Basic
public import Backport.Patch.Mathlib.RingTheory.Int.Basic
public import Backport.Patch.Mathlib.RingTheory.Localization.NumDen
public import Backport.Patch.Mathlib.RingTheory.Trace.Basic


/-!
The Dirichlet convolution of two arithmetic functions on the nonzero ideals of the ring of integers
of a number field `K` sums over the factorizations `B * C = A` of a nonzero ideal `A`. This file
constructs that index set, defines the convolution, and proves that it makes
`TauCeti.IdealArithmeticFunction K` a commutative monoid with identity
`TauCeti.IdealArithmeticFunction.delta`, bilinear over the pointwise additive structure.
It also transports this operation through `TauCeti.normCoeff` to Mathlib's Dirichlet convolution
on `ArithmeticFunction ℂ`.

* `TauCeti.IdealArithmeticFunction.delta` is the ideal arithmetic function that is `1` at the unit
  ideal and `0` elsewhere.
* `TauCeti.Ideal.divisorsAntidiagonal A` is the finite set of pairs `(B, C)` of nonzero ideals with
  `B * C = A`; it is the ideal analogue of Mathlib's `Nat.divisorsAntidiagonal`.
* `TauCeti.IdealArithmeticFunction.convolution f g` is the ideal Dirichlet convolution.
* `TauCeti.IdealArithmeticFunction.convolutionPow f n` is the `n`-fold convolution power of `f`.

* `TauCeti.IdealArithmeticFunction.convolution_comm`,
  `TauCeti.IdealArithmeticFunction.convolution_assoc`,
  `TauCeti.IdealArithmeticFunction.delta_convolution` and
  `TauCeti.IdealArithmeticFunction.convolution_delta`: the convolution monoid laws.
* `TauCeti.IdealArithmeticFunction.convolution_add` and
  `TauCeti.IdealArithmeticFunction.add_convolution`: bilinearity over pointwise addition.
* `TauCeti.IdealArithmeticFunction.convolution_one_one_ne_mul`: ideal convolution is not the
  pointwise product.
* `TauCeti.normCoeff_delta`, `TauCeti.normCoeff_convolution`, and
  `TauCeti.normCoeff_convolutionPow`: regrouping by absolute norm transports the convolution
  identity, convolution, and convolution powers to Mathlib arithmetic functions.

`TauCeti.IdealArithmeticFunction K` is a `Pi` type, so it already carries Mathlib's *pointwise*
`CommRing` structure, in which `f * g` is `fun A => f A * g A` and `1` is the everywhere-one
function. Convolution is therefore deliberately **not** registered as a `Mul` instance and its
identity is the separate function `TauCeti.IdealArithmeticFunction.delta`, so that pointwise
multiplication and ideal convolution stay distinct operations on one carrier. The monoid laws are
stated as ordinary theorems about `TauCeti.IdealArithmeticFunction.convolution`, and
`TauCeti.IdealArithmeticFunction.convolution_one_one_ne_mul` records that the two products really do
differ. Consequently iterated convolution is the explicit
`TauCeti.IdealArithmeticFunction.convolutionPow` rather than a `Monoid.npow`.

Excluding the zero ideal from the carrier is what makes the index set finite: `⊥ * J = ⊥` for every
`J`, so the zero ideal has infinitely many factorizations while a nonzero ideal has only finitely
many, by Mathlib's `UniqueFactorizationMonoid.fintypeSubtypeDvd` for the unique factorization
monoid `Ideal (𝓞 K)`.

The ideal Möbius inversion of `TauCeti/NumberTheory/ArithmeticDirichletSeries/Moebius.lean` and
the Euler products of `TauCeti/NumberTheory/ArithmeticDirichletSeries/EulerProduct/` are built on
this convolution.

* J. Neukirch, *Algebraic Number Theory*, Chapter VII.
* G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, Chapters II--III.
-/

public section

namespace TauCeti

open scoped nonZeroDivisors NumberField

namespace IdealArithmeticFunction

variable {K : Type*} [Field K]

/-! ### The convolution identity -/

open Classical in
/-- The **delta function** on nonzero ideals: `1` at the unit ideal and `0` elsewhere. It is the
identity for ideal convolution. It is *not* the pointwise unit `(1 : IdealArithmeticFunction K)`,
which is the everywhere-one function. -/
noncomputable def delta : IdealArithmeticFunction K := fun A => if A = 1 then 1 else 0

/-- The delta function takes the value `1` at the unit ideal. -/
@[simp]
theorem delta_one : delta (1 : (Ideal (𝓞 K))⁰) = 1 := by
  simp [delta]

/-- The delta function vanishes away from the unit ideal. -/
@[simp]
theorem delta_of_ne_one {A : (Ideal (𝓞 K))⁰} (hA : A ≠ 1) : delta A = 0 := by
  simp [delta, hA]

end IdealArithmeticFunction

variable {K : Type*} [Field K] [NumberField K]

namespace Ideal

/-! ### The antidiagonal of a nonzero ideal -/

/-- A nonzero ideal admits only finitely many factorizations into two nonzero ideals. This is where
the exclusion of `⊥` from the carrier bites: every ideal `J` satisfies `⊥ * J = ⊥`. -/
theorem finite_setOf_mul_eq (A : (Ideal (𝓞 K))⁰) :
    {p : (Ideal (𝓞 K))⁰ × (Ideal (𝓞 K))⁰ | p.1 * p.2 = A}.Finite := by
  let hfin : Fintype {I : Ideal (𝓞 K) // I ∣ (A : Ideal (𝓞 K))} :=
    UniqueFactorizationMonoid.fintypeSubtypeDvd _ (nonZeroDivisors.coe_ne_zero A)
  have hdvd : {I : Ideal (𝓞 K) | I ∣ (A : Ideal (𝓞 K))}.Finite :=
    Set.Finite.ofFinset
      (Finset.univ.image (Subtype.val : {I : Ideal (𝓞 K) // I ∣ (A : Ideal (𝓞 K))} → _))
      (by simp)
  -- The first factor of a factorization divides `A` and determines the second factor.
  refine Set.Finite.of_finite_image (f := fun p => ((p.1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)))
    (hdvd.subset ?_) ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨(p.2 : Ideal (𝓞 K)), by simpa using congrArg Subtype.val hp.symm⟩
  · rintro p hp q hq hpq
    have h1 : p.1 = q.1 := Subtype.ext hpq
    have h2 : p.2 = q.2 := by
      refine mul_left_cancel (a := p.1) ?_
      rw [hp, ← hq, h1]
    exact Prod.ext h1 h2

/-- The **antidiagonal** of a nonzero ideal `A`: the finite set of pairs `(B, C)` of nonzero ideals
with `B * C = A`. It is the index set of the ideal Dirichlet convolution, and the ideal analogue of
Mathlib's `Nat.divisorsAntidiagonal`. -/
noncomputable def divisorsAntidiagonal (A : (Ideal (𝓞 K))⁰) :
    Finset ((Ideal (𝓞 K))⁰ × (Ideal (𝓞 K))⁰) :=
  (finite_setOf_mul_eq A).toFinset

/-- A pair lies in the antidiagonal of `A` exactly when its two entries multiply to `A`. -/
@[simp]
theorem mem_divisorsAntidiagonal {A : (Ideal (𝓞 K))⁰} {p : (Ideal (𝓞 K))⁰ × (Ideal (𝓞 K))⁰} :
    p ∈ divisorsAntidiagonal A ↔ p.1 * p.2 = A := by
  simp [divisorsAntidiagonal]

end Ideal

namespace IdealArithmeticFunction

/-! ### Ideal convolution -/

/-- The **ideal Dirichlet convolution** of two ideal arithmetic functions: the value at a nonzero
ideal `A` is the sum of `f B * g C` over the factorizations `B * C = A` into nonzero ideals. -/
noncomputable def convolution (f g : IdealArithmeticFunction K) : IdealArithmeticFunction K :=
  fun A => ∑ p ∈ Ideal.divisorsAntidiagonal A, f p.1 * g p.2

/-- The defining formula for ideal convolution. -/
@[simp]
theorem convolution_apply (f g : IdealArithmeticFunction K) (A : (Ideal (𝓞 K))⁰) :
    convolution f g A = ∑ p ∈ Ideal.divisorsAntidiagonal A, f p.1 * g p.2 :=
  (rfl)

/-! ### The monoid laws -/

/-! ### Bilinearity over the pointwise additive structure -/

/-! ### Iterated convolution -/

/-! ### Convolution is not the pointwise product -/

end IdealArithmeticFunction

/-! ## Compatibility with Dirichlet convolution -/

variable (K : Type*) [Field K] [NumberField K]

/-- Regrouping sends the identity for ideal convolution to the identity for Mathlib's Dirichlet
convolution. -/
@[simp]
theorem normCoeff_delta : normCoeff K IdealArithmeticFunction.delta = 1 := by
  classical
  ext n
  by_cases hn : n = 1
  · subst n
    rw [normCoeff_apply_one, IdealArithmeticFunction.delta_one]
    simp
  · simp only [normCoeff_eq_sum_absNormFiber, ArithmeticFunction.one_apply, hn]
    apply Finset.sum_eq_zero
    intro I hI
    apply IdealArithmeticFunction.delta_of_ne_one
    intro hI_one
    subst I
    have hnorm := Ideal.mem_absNormFiber.mp hI
    exact hn (by simpa using hnorm.symm)

/-- Regrouping by absolute norm transports ideal convolution to Mathlib's Dirichlet convolution
of arithmetic functions. -/
@[simp]
theorem normCoeff_convolution (f g : IdealArithmeticFunction K) :
    normCoeff K (f.convolution g) = normCoeff K f * normCoeff K g := by
  ext n
  rcases n with _ | n
  · simp
  simp only [normCoeff_eq_sum_absNormFiber, IdealArithmeticFunction.convolution_apply,
    ArithmeticFunction.mul_apply, Finset.sum_mul_sum, Finset.sum_sigma']
  -- Reindex `(A, (B, C))` by `((N B, N C), (B, C))`, with inverse
  -- `(d, (B, C)) ↦ (B * C, (B, C))`; `map_mul` makes both maps preserve the norm fibre.
  refine Finset.sum_nbij'
    (fun ⟨_, p⟩ ↦
      ⟨(Ideal.absNorm (p.1 : Ideal (𝓞 K)), Ideal.absNorm (p.2 : Ideal (𝓞 K))),
        ⟨p.1, p.2⟩⟩)
    (fun ⟨_d, ⟨B, C⟩⟩ ↦ ⟨B * C, (B, C)⟩) ?_ ?_ ?_ ?_ ?_ <;>
    simp only [Finset.mem_sigma, Ideal.mem_absNormFiber, Ideal.mem_divisorsAntidiagonal,
      Nat.mem_divisorsAntidiagonal] <;>
    aesop (add simp [map_mul])

end TauCeti
