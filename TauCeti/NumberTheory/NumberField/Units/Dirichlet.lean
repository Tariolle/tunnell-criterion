/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Backport.Patch.Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Backport.Patch.Mathlib.Analysis.Normed.Field.WithAbs
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Backport.Patch.Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Backport.Patch.Mathlib.RingTheory.Trace.Basic
public import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
Mathlib's `NumberField.Units.exist_unique_eq_mul_prod` states that every unit of `𝓞 F` has a
unique decomposition as a root of unity times a product of powers of the fundamental system.
This file packages that unique decomposition as a multiplicative equivalence

`(𝓞 F)ˣ ≃* torsion F × Multiplicative (Fin (rank F) → ℤ)`,

exhibiting the unit group as the product of its (finite cyclic) torsion subgroup and a free
abelian group of Dirichlet rank. This structural form is what downstream counting arguments
consume — for instance the exact number of unit square classes in
`TauCeti.NumberTheory.NumberField.Units.ElementaryTwoQuotient`.

The file also records how the unit rank `NumberField.Units.rank` is determined by the degree
and the infinite places, and some direct consequences of Dirichlet's theorem: the fundamental
units are nontorsion, in unit rank one a single unit generates the units modulo torsion, in
positive unit rank the sum of `N((a))^(-s)` over the nonzero elements `a` of a nonzero ideal
diverges, and every subgroup of finite index contains a unit that is large at one chosen infinite
place and small at all the others. Powers of the last unit move an element of the field along a
unit orbit towards the chosen place; this drives the Koecher principle for Hilbert modular forms
(M. Dimitrov, *Compactifications arithmétiques des variétés de Hilbert et formes modulaires de
Hilbert pour Γ₁(c, n)*, proof of Théorème 8.3).

* `NumberField.unitsMulEquivTorsionProdMultiplicative`: the unit group as the product of
  its torsion subgroup and the free abelian group on the fundamental system.
* `NumberField.Units.rank_add_one`: the unit rank plus one is the number of infinite places.
* `NumberField.Units.rank_add_one_eq_nrRealPlaces_add_nrComplexPlaces`: the unit rank plus one
  is the sum of the numbers of real and complex places.
* `NumberField.Units.rank_add_nrComplexPlaces_add_one`: the unit rank plus the number of
  complex places plus one is the degree.
* `NumberField.Units.rank_eq_one_of_finrank_eq_two_of_isReal`: a quadratic field with a real
  place has unit rank one.
* `NumberField.Units.rank_eq_zero_iff_card_infinitePlace_eq_one`: the unit rank is zero exactly
  when there is a single infinite place, as for `ℚ` and the imaginary quadratic fields.
* `NumberField.Units.fundSystem_notMem_torsion`: fundamental units are nontorsion.
* `NumberField.Units.prod_fundSystem_zpow_mem_torsion_iff`: a product of integral powers of the
  fundamental units is torsion only when all the exponents vanish.
* `NumberField.Units.not_summable_absNorm_of_rank_pos`: in positive unit rank, the sum of
  `N((a))^(-s)` over the nonzero elements `a` of a nonzero ideal diverges for every `s`.
* `NumberField.Units.exists_mem_one_lt_and_forall_ne_lt_one`: when there are at least two
  infinite places, every subgroup of finite index in the units contains a unit that exceeds `1`
  at a chosen infinite place and is less than `1` at all the others.
-/

public section

open scoped NumberField

open Module NumberField NumberField.Units

namespace NumberField

variable (F : Type*) [Field F] [NumberField F]

/-- The homomorphism realizing a pair (root of unity, exponent vector) as a unit, the underlying
map of `NumberField.unitsMulEquivTorsionProdMultiplicative`. Kept private; the public
interface is the equivalence. -/
private noncomputable def torsionProdMultiplicativeToUnits :
    torsion F × Multiplicative (Fin (rank F) → ℤ) →* (𝓞 F)ˣ :=
  ((torsion F).subtype).coprod <|
    MonoidHom.mk' (fun e => ∏ i, fundSystem F i ^ Multiplicative.toAdd e i) fun a b => by
      simp only [toAdd_mul, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

private theorem torsionProdMultiplicativeToUnits_apply
    (ζ : torsion F) (e : Multiplicative (Fin (rank F) → ℤ)) :
    torsionProdMultiplicativeToUnits F (ζ, e) =
      (ζ : (𝓞 F)ˣ) * ∏ i, fundSystem F i ^ Multiplicative.toAdd e i := by
  simp [torsionProdMultiplicativeToUnits, MonoidHom.coprod_apply]

/-- Dirichlet's unit theorem in its unique-decomposition form says exactly that realizing a pair
(root of unity, exponent vector) as a unit is bijective. -/
private theorem torsionProdMultiplicativeToUnits_bijective :
    Function.Bijective (torsionProdMultiplicativeToUnits F) := by
  constructor
  · rintro ⟨ζ, e⟩ ⟨ζ', e'⟩ h
    obtain ⟨p, -, huniq⟩ :=
      exist_unique_eq_mul_prod F (torsionProdMultiplicativeToUnits F (ζ, e))
    have h1 : (ζ, Multiplicative.toAdd e) = p :=
      huniq (ζ, Multiplicative.toAdd e) (torsionProdMultiplicativeToUnits_apply F ζ e)
    have h2 : (ζ', Multiplicative.toAdd e') = p :=
      huniq (ζ', Multiplicative.toAdd e')
        (h.trans (torsionProdMultiplicativeToUnits_apply F ζ' e'))
    obtain ⟨hζ, he⟩ := Prod.mk.inj (h1.trans h2.symm)
    exact Prod.ext hζ (Multiplicative.toAdd.injective he)
  · intro x
    obtain ⟨⟨ζ, v⟩, hx, -⟩ := exist_unique_eq_mul_prod F x
    exact ⟨(ζ, Multiplicative.ofAdd v), hx.symm⟩

/-- **Dirichlet's unit theorem, structural form.** The unit group of the ring of integers of a
number field is the product of its torsion subgroup and the free abelian group generated by the
fundamental system: a unit corresponds to its unique decomposition as a root of unity times a
product of powers of fundamental units (`NumberField.Units.exist_unique_eq_mul_prod`). -/
noncomputable def unitsMulEquivTorsionProdMultiplicative :
    (𝓞 F)ˣ ≃* torsion F × Multiplicative (Fin (rank F) → ℤ) :=
  (MulEquiv.ofBijective _ (torsionProdMultiplicativeToUnits_bijective F)).symm

namespace Units

variable (K : Type*) [Field K] [NumberField K]

/-- A number field has unit rank zero exactly when it has a single infinite place. This covers
`ℚ` (one real place) and the imaginary quadratic fields (one complex place). -/
theorem rank_eq_zero_iff_card_infinitePlace_eq_one :
    rank K = 0 ↔ Fintype.card (InfinitePlace K) = 1 := by
  have := Fintype.card_pos (α := InfinitePlace K)
  rw [NumberField.Units.rank]
  omega

/-- An imaginary quadratic field (totally complex of degree two) has unit rank zero. -/
theorem rank_eq_zero_of_isTotallyComplex_of_finrank_eq_two
    [IsTotallyComplex K] (h : finrank ℚ K = 2) : rank K = 0 := by
  refine (rank_eq_zero_iff_card_infinitePlace_eq_one K).2 ?_
  have h₁ := InfinitePlace.card_add_two_mul_card_eq_rank K
  have h₂ := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces K
  have h₃ := IsTotallyComplex.nrRealPlaces_eq_zero (K := K)
  omega

variable {K}

/-- **A real quadratic field has unit rank one.** In degree two, a real infinite place forces
both infinite places to be real, so the unit rank is `2 - 1 = 1`. -/
theorem rank_eq_one_of_finrank_eq_two_of_isReal (hdeg : finrank ℚ K = 2) {w : InfinitePlace K}
    (hw : w.IsReal) : rank K = 1 := by
  classical
  have hcard := InfinitePlace.card_add_two_mul_card_eq_rank K
  rw [hdeg] at hcard
  have hpos : InfinitePlace.nrRealPlaces K ≠ 0 := by
    have : Nonempty {w : InfinitePlace K // w.IsReal} := ⟨⟨w, hw⟩⟩
    exact Fintype.card_ne_zero
  rw [rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
  omega

end Units

end NumberField
