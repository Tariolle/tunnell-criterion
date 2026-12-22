/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.ClassGroup.Basic
public import TauCeti.Algebra.Group.ElementaryTwoQuotient.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.RingTheory.FractionalIdeal.Basic
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Backport.Patch.Mathlib.RingTheory.Localization.NumDen


/-!
For a domain `R` (for the genus-theory application, the ring of integers `𝓞 K` of a number field,
whose class group is finite), the **class group** `ClassGroup R` is an abelian group, and genus
theory studies its `2`-part through the quotient by its subgroup of squares,
`Cl(R) / Cl(R)²`. Every element of this quotient has order dividing `2`, so it is a vector space
over `𝔽₂ = ZMod 2`; its dimension is the **2-rank** of the class group, the quantity the genus-field
theorems compute.

⚠ This quotient is the **maximal elementary-2 quotient** of the class group, *not* the 2-torsion
subgroup `Cl(R)[2] = {C | C² = 1}`. The two are different objects — a quotient and a subgroup — but
for a finite abelian group they have the same cardinality (see
`card_elementaryTwoQuotient_eq_card_twoTorsion`); we keep them distinct in names and statements.

The construction itself is the general `TauCeti.ElementaryTwoQuotient` of a commutative group,
specialized here to `G = ClassGroup R` under genus-theory names. The same general construction is
the square-class group `Kˣ ⧸ (Kˣ)²` of `TauCeti.FieldTheory.SquareClassGroup.Basic` for `G = Kˣ`.

* `ClassGroup.ElementaryTwoQuotient`: the quotient `Cl(R) ⧸ Cl(R)²`, a `ZMod 2`-module.
* `ClassGroup.elementaryTwoQuotientMk`, `elementaryTwoQuotientMk_def`, and
  `elementaryTwoQuotientMk_eq_zero_iff`: the class of an ideal class, its unfolding to
  `TauCeti.elementaryTwoQuotientMk`, and triviality iff that class is a square;
  `elementaryTwoQuotientMk_mul`, `elementaryTwoQuotientMk_one`, `elementaryTwoQuotientMk_inv`,
  `elementaryTwoQuotientMk_div`, `elementaryTwoQuotientMk_pow`, and
  `elementaryTwoQuotientMk_prod` record its additivity, while `elementaryTwoQuotientMk_surjective`
  and `elementaryTwoQuotientMk_eq_iff` give surjectivity and the equality criterion.
* `ClassGroup.elementaryTwoQuotientCongr` and `elementaryTwoQuotientCongr_def`: a multiplicative
  equivalence of class groups induces a `ZMod 2`-linear equivalence of their elementary-2
  quotients, unfolding to `TauCeti.elementaryTwoQuotientCongr`, with
  `elementaryTwoQuotientCongr_apply_eq_self_of_apply_eq_inv` recording that an automorphism acting
  pointwise by inversion (e.g. quadratic conjugation) is the identity on `Cl(R)/Cl(R)²`.
* `ClassGroup.card_elementaryTwoQuotient_eq_card_twoTorsion`: `|Cl(R)/Cl(R)²| = |Cl(R)[2]|`,
  the quotient and the 2-torsion subgroup have equal cardinality.
* `ClassGroup.twoRank` and `card_elementaryTwoQuotient_eq_two_pow_twoRank`: the 2-rank, with
  `|Cl(R)/Cl(R)²| = 2 ^ twoRank`.
* `ClassGroup.card_elementaryTwoQuotient_dvd_card` and
  `ClassGroup.two_pow_twoRank_dvd_card`: the quotient cardinality and its rank form divide
  the class-group cardinality.
-/

public section

namespace ClassGroup

variable (R : Type*) [CommRing R] [IsDomain R]

/-- **The maximal elementary-2 quotient `Cl(R)/Cl(R)²` of the class group**, the general
`TauCeti.ElementaryTwoQuotient` specialized to `ClassGroup R`. -/
abbrev ElementaryTwoQuotient : Type _ := TauCeti.ElementaryTwoQuotient (ClassGroup R)

variable {R}

variable (R)

/-- **The 2-rank of the class group**: the `ZMod 2` dimension of the maximal elementary-2
quotient `Cl(R)/Cl(R)²` (zero, by convention of `Module.finrank`, when the quotient is
infinite-dimensional). In genus-theory applications the `t - 1` formula belongs to the narrow
class group; for imaginary fields the narrow and ordinary class groups coincide. -/
noncomputable def twoRank : ℕ :=
  TauCeti.twoRank (ClassGroup R)

/-- The 2-rank of the class group is the `ZMod 2` dimension of its maximal elementary-2 quotient
`Cl(R) / Cl(R)²`. -/
@[simp] theorem twoRank_def :
    twoRank R = Module.finrank (ZMod 2) (ElementaryTwoQuotient R) :=
  TauCeti.twoRank_def (ClassGroup R)

variable {R}

variable (R)

variable [Finite (ClassGroup R)]

end ClassGroup
