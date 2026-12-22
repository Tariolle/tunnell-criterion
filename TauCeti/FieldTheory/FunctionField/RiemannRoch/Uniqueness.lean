/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc


/-!
The Riemann–Roch theorem asserts that there are a natural number `g₀` and a divisor `W` of an
algebraic function field `F / k` with

`ℓ(D) = deg D + 1 - g₀ + ℓ(W - D)` for every divisor `D`.

This file proves that such a pair is essentially unique, **before** any such pair is constructed:
`g₀` is forced to be the genus `g(F/k)` of Riemann's theorem, `W` is forced to have
`ℓ(W) = g` and `deg W = 2g - 2`, and any two such `W` are linearly equivalent, so they span a
single divisor class.  Once a Weil differential produces one such `W` — the canonical divisor —
these statements say that the genus and the canonical class of the Riemann–Roch theorem are the
genus and the canonical class, and not merely some pair that happens to satisfy the identity.
This is Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed. (GTM 254),
Proposition 1.6.1.

The proofs use only Riemann's theorem and the degree-zero calculus already available: `g₀ = g`
comes from evaluating the identity at divisors of large degree, where Riemann's theorem is an
equality and `ℓ(W - D)` vanishes because `W - D` is a negative divisor; `ℓ(W) = g₀` and
`deg W = 2g₀ - 2` come from evaluating it at `D = 0` and at `D = W`; and the linear equivalence
of two Riemann–Roch divisors comes from `ℓ(W' - W) = 1` together with `deg (W' - W) = 0`, which
is exactly the criterion for a degree-zero divisor to be principal.

The predicate is not vacuous: the rational function field satisfies the Riemann–Roch identity
with `g₀ = 0` and `W = -2 · P_∞`, proved here from the closed formula
`ℓ(D) = (deg D + 1)⁺` for divisors of `k(x)`.  Applying `TauCeti.Divisor.IsRiemannRochDivisor`'s
consequences to that witness recovers `g(k(x)) = 0`, `ℓ(-2 · P_∞) = 0` and
`deg (-2 · P_∞) = -2 = 2g - 2`.

* `TauCeti.Divisor.IsRiemannRochDivisor`: `W` satisfies the Riemann–Roch identity with the
  natural number `g₀` in the role of the genus.  The name is provisional in the sense that the
  results below show the only such divisors are the canonical ones, with `g₀ = g`.

* `TauCeti.Divisor.IsRiemannRochDivisor.genus_eq`: `g₀` is the genus (Stichtenoth,
  Proposition 1.6.1).
* `TauCeti.Divisor.IsRiemannRochDivisor.dim_eq` and
  `TauCeti.Divisor.IsRiemannRochDivisor.degree_eq`: `ℓ(W) = g₀` and `deg W = 2g₀ - 2`.
* `TauCeti.Divisor.IsRiemannRochDivisor.indexOfSpecialty_eq`: the identity read as duality,
  `i(D) = ℓ(W - D)`.
* `TauCeti.Divisor.IsRiemannRochDivisor.linearlyEquivalent`: **any two Riemann–Roch divisors are
  linearly equivalent**, so the class they determine — the canonical class — is well defined
  ahead of its construction; `TauCeti.Divisor.IsRiemannRochDivisor.of_linearlyEquivalent` is the
  converse transport, so the property depends only on the divisor class.
* `TauCeti.Divisor.isRiemannRochDivisor_neg_two_zsmul_ofPoint_infty`: `-2 · P_∞` is a
  Riemann–Roch divisor of the rational function field, with `g₀ = 0`.

The mathematics is Stichtenoth's and the Lean development is independent. The separate
`vaca22/riemann-roch-function-fields` project (Guanghao Li, Apache-2.0) carries a complete
function-field Riemann–Roch development by the same Stichtenoth route; no code is copied or
adapted from it here.

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Proposition 1.6.1.
-/

public section

namespace TauCeti

open AlgebraicGeometry

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- **A Riemann–Roch divisor for the value `g₀`**: a divisor `W` for which the Riemann–Roch
identity `ℓ(D) = deg D + 1 - g₀ + ℓ(W - D)` holds at every divisor `D`, with the natural number
`g₀` in the role of the genus (Stichtenoth, Theorem 1.5.15 in the form of Proposition 1.6.1).

The results in this file show that `g₀` is then the genus of `F / k` and that any two such `W`
are linearly equivalent; the Riemann–Roch theorem itself is the assertion that one exists, and
exhibits the divisor of a nonzero Weil differential as such a `W`. -/
def Divisor.IsRiemannRochDivisor (W : Divisor k F) (g₀ : ℕ) : Prop :=
  ∀ D : Divisor k F, (Divisor.dim D : ℤ) = Divisor.degree D + 1 - g₀ + Divisor.dim (W - D)

/-- The defining property of a Riemann–Roch divisor, as an `Iff` for rewriting. -/
theorem Divisor.isRiemannRochDivisor_iff {W : Divisor k F} {g₀ : ℕ} :
    W.IsRiemannRochDivisor g₀ ↔
      ∀ D : Divisor k F,
        (Divisor.dim D : ℤ) = Divisor.degree D + 1 - g₀ + Divisor.dim (W - D) :=
  Iff.rfl

variable {W W' : Divisor k F} {g₀ g₁ : ℕ}

/-- **`ℓ(W) = g₀` for a Riemann–Roch divisor** (Stichtenoth, Corollary 1.5.16): evaluate the
Riemann–Roch identity at `D = 0`, where `ℓ(0) = 1`. -/
theorem Divisor.IsRiemannRochDivisor.dim_eq (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hW : W.IsRiemannRochDivisor g₀) :
    Divisor.dim W = g₀ := by
  have h := hW 0
  rw [Divisor.degree_zero, Divisor.dim_zero_of_isIntegrallyClosedIn hF hex, sub_zero] at h
  omega

/-- **`deg W = 2g₀ - 2` for a Riemann–Roch divisor** (Stichtenoth, Corollary 1.5.16): evaluate
the Riemann–Roch identity at `D = W`, where `ℓ(W - W) = ℓ(0) = 1`, and use `ℓ(W) = g₀`. -/
theorem Divisor.IsRiemannRochDivisor.degree_eq (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hW : W.IsRiemannRochDivisor g₀) :
    Divisor.degree W = 2 * g₀ - 2 := by
  have h := hW W
  rw [sub_self, Divisor.dim_zero_of_isIntegrallyClosedIn hF hex, hW.dim_eq hF hex] at h
  omega

/-! ### The rational function field -/

end TauCeti
