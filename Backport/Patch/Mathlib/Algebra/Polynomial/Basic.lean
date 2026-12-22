/-
Copyright (c) 2018 Chris Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Hughes, Johannes Hölzl, Kim Morrison, Jens Wagemaker

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Algebra.Ring.Action.Rat
public import Mathlib.Data.Finset.Sort
public import Backport.Patch.Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Backport.Patch.Mathlib.Algebra.FreeMonoid.Basic
public import Backport.Patch.Mathlib.Algebra.Group.Prod
public import Backport.Patch.Mathlib.Algebra.MonoidAlgebra.Defs
public import Backport.Patch.Mathlib.Algebra.Order.Group.Action
public import Backport.Patch.Mathlib.Algebra.Ring.Equiv
public import Backport.Patch.Mathlib.Algebra.Ring.Parity
public import Backport.Patch.Mathlib.Basic.Unique
public import Backport.Patch.Mathlib.Data.Subtype
public import Backport.Patch.Mathlib.Logic.Equiv.Prod
public import Backport.Patch.Mathlib.Logic.Equiv.Set
public import Backport.Patch.Mathlib.Order.Fin.Basic
public import Backport.Patch.Mathlib.Order.Hom.Basic
public import Backport.Patch.Mathlib.Order.RelIso.Basic
public import Backport.Patch.Mathlib.Order.Setoid.Basic

/- Declarations of `Mathlib.Algebra.Polynomial.Basic` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


/-!
# Theory of univariate polynomials

This file defines `Polynomial R`, the type of univariate polynomials over the semiring `R`, builds
a semiring structure on it, and gives basic definitions that are expanded in other files in this
directory.

## Main definitions

* `monomial n a` is the polynomial `a X^n`. Note that `monomial n` is defined as an `R`-linear map.
* `C a` is the constant polynomial `a`. Note that `C` is defined as a ring homomorphism.
* `X` is the polynomial `X`, i.e., `monomial 1 1`.
* `p.sum f` is `∑ n ∈ p.support, f n (p.coeff n)`, i.e., one sums the values of functions applied
  to coefficients of the polynomial `p`.
* `p.erase n` is the polynomial `p` in which one removes the `c X^n` term.
* `ofMultiset s` is the monic polynomial `p` which has roots `s`.

There are often two natural variants of lemmas involving sums, depending on whether one acts on the
polynomials, or on the function. The naming convention is that one adds `index` when acting on
the polynomials. For instance,
* `sum_add_index` states that `(p + q).sum f = p.sum f + q.sum f`;
* `sum_add` states that `p.sum (fun n x ↦ f n x + g n x) = p.sum f + p.sum g`.
* Notation to refer to `Polynomial R`, as `R[X]` or `R[t]`.

## Implementation

Polynomials are defined using `R[ℕ]`, where `R` is a semiring.
The variable `X` commutes with every polynomial `p`: lemma `X_mul` proves the identity
`X * p = p * X`.  The relationship to `R[ℕ]` is through a structure
to make polynomials irreducible from the point of view of the kernel. Most operations
are irreducible since Lean cannot compute anyway with `AddMonoidAlgebra`. There are two
exceptions that we make semireducible:
* The zero polynomial, so that its coefficients are definitionally equal to `0`.
* The scalar action, to permit typeclass search to unfold it to resolve potential instance
  diamonds.

The raw implementation of the equivalence between `R[X]` and `R[ℕ]` is
done through `ofFinsupp` and `toFinsupp` (or, equivalently, `rcases p` when `p` is a polynomial
gives an element `q` of `R[ℕ]`, and conversely `⟨q⟩` gives back `p`). The
equivalence is also registered as a ring equiv in `Polynomial.toFinsuppIso`. These should
in general not be used once the basic API for polynomials is constructed.
-/

@[expose] public section

noncomputable section

namespace Polynomial

-- We parse `[`, `X`, `]` as separate tokens (`&"X"` matches the identifier `X` without making it a
-- keyword) rather than introducing a `[X]` token, as the latter would make `simp [X]` lex as
-- `simp` + `[X]`. The priority makes `R[X]` (where `R` is a variable) win over `GetElem` notation
-- `xs[i]` (where `xs` and `i` are variables) and over the `AddMonoidAlgebra` notation `R[M]`
-- (where `R` and `M` are variables) which has priority `high`.

scoped macro_rules
  | `($R[X]) => `(Polynomial $R)

end Polynomial

open AddMonoidAlgebra Finset Module
open Finsupp hiding single
open Function hiding Commute

namespace Polynomial

universe u

variable {R : Type u} {a b : R} {m n : ℕ}

section Semiring

variable [Semiring R] {p q : R[X]}

/-! ### Conversions to and from `AddMonoidAlgebra`

Since `R[X]` is not defeq to `R[ℕ]`, but instead is a structure wrapping
it, we have to copy across all the arithmetic operators manually, along with the lemmas about how
they unfold around `Polynomial.ofFinsupp` and `Polynomial.toFinsupp`.
-/

section AddMonoidAlgebra

variable (R)

end AddMonoidAlgebra

-- port: `Polynomial.ofFinsupp_single` dropped (no `.single` on `R[X]` at d13f23b7)

-- This is not a `simp` lemma as `monomial_zero_left` is more general.

-- Since `R[X]` is reducibly `AddMonoidAlgebra R ℕ`,  `AddMonoidAlgebra.addHom_ext` also  applies to
-- equalities in `R[X]`. We make this ext lemma have higher priority to avoid exposing
-- `AddMonoidAlgebra.single`. Once it is unified with `Polynomial.monomial`, this won't be necessary

-- Since `R[X]` is reducibly `AddMonoidAlgebra R ℕ`,  `AddMonoidAlgebra.addHom_ext` also  applies to
-- equalities in `R[X]`. We make this ext lemma have higher priority to avoid exposing
-- `AddMonoidAlgebra.single`. Once it is unified with `Polynomial.monomial`, this won't be necessary

-- Since `R[X]` is reducibly `AddMonoidAlgebra R ℕ`,  `AddMonoidAlgebra.addHom_ext` also  applies to
-- equalities in `R[X]`. We make this ext lemma have higher priority to avoid exposing
-- `AddMonoidAlgebra.single`. Once it is unified with `Polynomial.monomial`, this won't be necessary

-- this has the same content as the subsingleton

section Fewnomials

open Finset

end Fewnomials

-- the assumption `hf` is only necessary when the ring is trivial


end Semiring

section Ring

variable [Ring R]

end Ring

section Semiring

variable [Semiring R]

end Semiring

section DivisionSemiring
variable [DivisionSemiring R]

end DivisionSemiring

section DivisionRing

variable [DivisionRing R]

end DivisionRing

section repr

variable [Semiring R]

end repr

end Polynomial
