/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import TauCeti.LinearAlgebra.QuadraticForm.Representation
public import TauCeti.LinearAlgebra.QuadraticForm.Witt.Decomposition
import Mathlib.Data.ENat.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Radical
import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Basic
import TauCeti.LinearAlgebra.QuadraticForm.PosDef
public import Backport.Patch.Mathlib.FieldTheory.Galois.Basic


/-!
The *`u`-invariant* `u(K) ∈ ℕ∞` of a field `K` is the supremum of the dimensions of anisotropic
quadratic spaces over `K` (Kaplansky 1953; Lam, *Introduction to Quadratic Forms over Fields*,
Chapter XI, §6; Elman–Karpenko–Merkurjev, §36). Because every finite-dimensional `K`-vector space of
dimension `n` is `K`-linearly isomorphic to `Fin n → K`, taking the supremum over coordinate forms
`Q : QuadraticForm K (Fin n → K)` avoids any universe parameter while bounding the dimension of
every anisotropic quadratic space over `K` in any universe
(`QuadraticMap.Anisotropic.finrank_le_uInvariant`).

Defining `uInvariant K` directly via `QuadraticForm K (Fin n → K)` rather than diagonal
presentations makes the invariant valid in **every characteristic**, including characteristic two:
for instance, over `𝔽₂` every binary diagonal form `a x² + b y²` is isotropic while the binary norm
form `x² + x y + y²` is anisotropic, so `u(𝔽₂) = 2`. When `2` is invertible in `K`, every
anisotropic form is regular and diagonalizable, so `uInvariant K` agrees with the supremum of the
ranks of anisotropic classes in `RegularFormClass K`
(`TauCeti.uInvariant_eq_iSup_regularFormClass`).

* `TauCeti.uInvariant`: the `u`-invariant `u(K) : ℕ∞` of a field `K`.
* `QuadraticMap.Anisotropic.finrank_le_uInvariant` and
  `QuadraticForm.not_anisotropic_of_uInvariant_lt_finrank`: every anisotropic form over `K` has
  `finrank ≤ u(K)`, and every form of `finrank > u(K)` is isotropic.
* `TauCeti.uInvariant_le_natCast_iff`: `u(K) ≤ n` if and only if every quadratic form on
  `Fin (n + 1) → K` is isotropic.
* `TauCeti.one_le_uInvariant` and `TauCeti.uInvariant_ne_zero`: `1 ≤ u(K)` for every field `K`.
* `RingEquiv.uInvariant_eq`: isomorphic fields have equal `u`-invariants.
* `QuadraticForm.represents_of_radical_eq_bot_of_uInvariant_le_finrank` and
  `QuadraticForm.represents_of_uInvariant_le_finrank`: every quadratic form with trivial radical
  (or nondegenerate) of dimension at least `u(K)` represents every scalar in `K` (Lam XI.6.4 (1)).
* `TauCeti.RegularFormClass.rank_anisotropicPart_le_uInvariant` and
  `TauCeti.uInvariant_eq_iSup_regularFormClass`: compatibility with Witt decomposition and
  `RegularFormClass` when `2` is invertible.
* `TauCeti.isSquare_of_uInvariant_eq_one` and `TauCeti.uInvariant_eq_one_iff`: `u(K) = 1` implies
  every element of `K` is a square (in any characteristic), and the converse holds when `2` is
  invertible.
* `TauCeti.uInvariant_of_isAlgClosed`, `TauCeti.uInvariant_of_isSepClosed`,
  `TauCeti.uInvariant_of_finite`, and `TauCeti.uInvariant_eq_top_of_isStrictOrderedRing`:
  `u(K) = 1` for algebraically closed fields (and separably closed fields of characteristic `≠ 2`),
  `u(K) = 2` for finite fields (in all characteristics), and `u(K) = ⊤` for strictly ordered fields.

The nonarchimedean local-field evaluation `u(K) = 4` (O'Meara 63:19) is proved in
`TauCeti.NumberTheory.LocalField.QuadraticForm.Isotropy` (`TauCeti.uInvariant_eq_four`), and the
real specialization `u(ℝ) = ⊤` is recorded in `TauCeti.LinearAlgebra.QuadraticForm.Real`
(`TauCeti.uInvariant_real`).

* I. Kaplansky, *Quadratic forms*, J. Math. Soc. Japan **5** (1953), 200–207.
* T. Y. Lam, *Introduction to Quadratic Forms over Fields*, Chapter XI, §6, Examples 6.2 and
  Proposition 6.4.
* R. Elman, N. Karpenko, A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic Forms*,
  §36.
-/

public section

open QuadraticMap QuadraticForm

namespace TauCeti

universe u v

section General

variable {K : Type u} [Field K]

end General

section InvertibleTwo

variable {K : Type u} [Field K] [Invertible (2 : K)]

end InvertibleTwo

section FieldClasses

end FieldClasses

end TauCeti
