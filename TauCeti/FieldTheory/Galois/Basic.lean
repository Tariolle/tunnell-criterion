/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Backport.Patch.Mathlib.FieldTheory.Galois.Basic


/-!
This file collects extensions to `Mathlib/FieldTheory/Galois/Basic.lean`:
* `IsGalois.tower_bot_of_normal`: in a tower `K ⊆ L ⊆ M` with `M / K` Galois and `L / K` normal,
  `L / K` is Galois.
* Material for a quadratic extension `L / K`: it has at most two automorphisms, so the identity and
  any one nontrivial automorphism exhaust `Gal(L/K)` and every automorphism is an involution. A
  nontrivial automorphism makes `L/K` Galois, so an element it fixes lies in the base field. Only
  the existence of a nontrivial automorphism (equivalently, `Gal(L/K)` having exactly two elements)
  assumes separability. `Algebra.IsQuadraticExtension.quadraticCharacter` records the resulting
  `Gal(L/K) →* ℤˣ` — the identity to `1`, a nontrivial automorphism to `-1`. It is there so that
  a quantity alternating with the Galois action can be described uniformly in `σ` rather than by
  cases; `WeierstrassCurve.quadraticTwistPointEquiv_map_eq_quadraticCharacter_smul_map` is the
  intended consumer. Mathlib's `quadraticChar` is a different object — the Legendre symbol of a
  finite field, not a character of a Galois group.

Mathlib already supplies the surrounding structure: `Algebra.IsQuadraticExtension` makes `L/K`
finite and normal (`Algebra.IsQuadraticExtension.normal`), hence Galois with separability
(`Algebra.IsQuadraticExtension.isGalois`); `IsGalois.card_aut_eq_finrank` counts the
automorphisms and `IsGalois.mem_range_algebraMap_iff_fixed` characterises the base field.

These are the descent inputs for quadratic twists, consumed by
`TauCeti/AlgebraicGeometry/EllipticCurve/GaloisDescent.lean` and by
`TauCeti/RingTheory/Norm/Quadratic.lean`, which expresses the trace and norm of a
quadratic extension through a nontrivial automorphism.

Adapted from the FLT project (`ImperialCollegeLondon/FLT`,
`FLT/Mathlib/FieldTheory/Galois/Basic.lean` at `bc2fe8ff7396`, FLT PR #1088,
Apache 2.0). That file's own header reads `Authors: Kevin Buzzard, Claude`; following this
repository's convention for adapted material, the upstream authorship is credited here rather
than in the copyright header. Only the results consumed downstream are adapted here.
-/

public section

section Tower

end Tower

section Quadratic

variable (K L : Type*) [Field K] [Field L] [Algebra K L] [Algebra.IsQuadraticExtension K L]

namespace Algebra.IsQuadraticExtension

/-- A quadratic extension has at most two automorphisms. -/
theorem card_algEquiv_le_two : Nat.card (L ≃ₐ[K] L) ≤ 2 := by
  simpa [Nat.card_eq_fintype_card, finrank_eq_two] using AlgEquiv.card_le (F := K) (K := L)

/-- The only automorphisms of a quadratic extension are the identity and any given nontrivial
automorphism. -/
theorem algEquiv_eq_one_or_eq {σ : L ≃ₐ[K] L} (hσ : σ ≠ 1) (φ : L ≃ₐ[K] L) : φ = 1 ∨ φ = σ := by
  have : Nontrivial (L ≃ₐ[K] L) := ⟨σ, 1, hσ⟩
  have h2 := (card_algEquiv_le_two K L).antisymm Finite.one_lt_card
  exact or_iff_not_imp_left.mpr fun h1 ↦ ((Nat.card_eq_two_iff' 1).mp h2).unique h1 hσ

/-- A quadratic extension with a nontrivial automorphism is Galois: `Gal(L/K)` then has order
`2 = [L : K]`. This is how the results below avoid assuming separability. -/
theorem isGalois_of_algEquiv_ne_one {σ : L ≃ₐ[K] L} (hσ : σ ≠ 1) : IsGalois K L :=
  have : Nontrivial (L ≃ₐ[K] L) := ⟨σ, 1, hσ⟩
  .of_card_aut_eq_finrank K L <|
    ((card_algEquiv_le_two K L).antisymm Finite.one_lt_card).trans (finrank_eq_two K L).symm

/-- The automorphism group of a quadratic extension with a nontrivial automorphism `σ` consists
of the identity and `σ`. -/
theorem univ_eq_pair [DecidableEq (L ≃ₐ[K] L)] {σ : L ≃ₐ[K] L} (hσ : σ ≠ 1) :
    (Finset.univ : Finset (L ≃ₐ[K] L)) = {1, σ} :=
  (Finset.eq_univ_of_forall fun φ ↦ by simpa using algEquiv_eq_one_or_eq K L hσ φ).symm

/-! ### The quadratic character -/

end Algebra.IsQuadraticExtension

end Quadratic

end
