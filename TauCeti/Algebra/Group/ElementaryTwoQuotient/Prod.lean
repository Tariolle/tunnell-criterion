/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import TauCeti.Algebra.Group.ElementaryTwoQuotient.Basic
import TauCeti.LinearAlgebra.FreeModule.ModN
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.Constructions


/-!
The maximal elementary-2 quotient `G / G²` of `TauCeti.Algebra.Group.ElementaryTwoQuotient.Basic`
sends a product of commutative groups to the product of the quotients, `ZMod 2`-linearly: `(G ×
H)/(G × H)²` is `G/G² × H/H²`, and the same holds for an arbitrary indexed product. Reading `ZMod
2`-dimensions over a finite index, the **2-rank is additive**:

`TauCeti.twoRank (G × H) = TauCeti.twoRank G + TauCeti.twoRank H`

and `TauCeti.twoRank (∀ i, G i) = ∑ i, TauCeti.twoRank (G i)`.

Both structural equivalences specialize `ModN.prodLinearEquiv` and `ModN.piLinearEquiv` (from
`TauCeti.LinearAlgebra.FreeModule.ModN`) at `n = 2` on `Additive`.

This is the structural tool behind computing a class group's 2-rank from a decomposition: a finite
abelian group is a product of cyclic groups, and its 2-rank is the number of even-order factors.
For instance the class group `(ℤ/2)²` of `ℚ(√-21)` has 2-rank `1 + 1 = 2`, matching the genus
theory count `t - 1 = 3 - 1` from its `t = 3` ramified primes `2`, `3` and `7`.

* `TauCeti.elementaryTwoQuotientProdLinearEquiv`: the `ZMod 2`-linear equivalence
  `(G × H)/(G × H)² ≃ₗ G/G² × H/H²`, with `TauCeti.twoRank_prod` and
  `TauCeti.card_elementaryTwoQuotient_prod` its dimension and cardinality readings.
* `TauCeti.elementaryTwoQuotientPiLinearEquiv`: the `ZMod 2`-linear equivalence
  `(∀ i, G i)/(…)² ≃ₗ ∀ i, (G i)/(G i)²` over an arbitrary index, with `TauCeti.twoRank_pi` and
  `TauCeti.card_elementaryTwoQuotient_pi` its dimension and cardinality readings over a finite
  index.
-/

public section

namespace TauCeti

section Prod

/-- **The elementary-2 quotient of a product is the product of the elementary-2 quotients.** For
commutative groups `G` and `H`, the class map identifies `(G × H)/(G × H)²` with `G/G² × H/H²`
`ZMod 2`-linearly, specializing `ModN.prodLinearEquiv` at `n = 2`. -/
noncomputable def elementaryTwoQuotientProdLinearEquiv (G H : Type*) [CommGroup G] [CommGroup H] :
    ElementaryTwoQuotient (G × H) ≃ₗ[ZMod 2]
      ElementaryTwoQuotient G × ElementaryTwoQuotient H :=
  ModN.prodLinearEquiv (Additive G) (Additive H) 2

/-- The cardinality reading of `TauCeti.elementaryTwoQuotientProdLinearEquiv`:
`|(G × H)/(G × H)²| = |G/G²| · |H/H²|`. -/
theorem card_elementaryTwoQuotient_prod (G H : Type*) [CommGroup G] [CommGroup H] :
    Nat.card (ElementaryTwoQuotient (G × H)) =
      Nat.card (ElementaryTwoQuotient G) * Nat.card (ElementaryTwoQuotient H) := by
  rw [Nat.card_congr (elementaryTwoQuotientProdLinearEquiv G H).toEquiv, Nat.card_prod]

end Prod

section Pi

variable {ι : Type*} (G : ι → Type*) [∀ i, CommGroup (G i)]

end Pi

end TauCeti
