/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.FrickePartner
public import TauCeti.Algebra.Module.ZLattice.Level
public import TauCeti.Algebra.AddCircle
public import TauCeti.LinearAlgebra.FiniteBilinearModule.Cyclic
public import TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.Prod
public import TauCeti.LinearAlgebra.FiniteBilinearModule.Orthogonal.GaussSum
public import TauCeti.LinearAlgebra.FiniteBilinearModule.GaussSum
public import TauCeti.LinearAlgebra.IntegralLattice.Milgram
public import TauCeti.LinearAlgebra.IntegralLattice.Level
public import TauCeti.LinearAlgebra.IntegralLattice.Scaling
public import TauCeti.LinearAlgebra.IntegralLattice.Gram
public import TauCeti.LinearAlgebra.IntegralLattice.Norm
public import TauCeti.LinearAlgebra.QuadraticForm.RegularFormClass.Discriminant
public import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Real.Irrational
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic


/-!
Let `L` be a `ℤ`-submodule of a real inner product space `E`, with discriminant group
`A_L = L^∨ ⧸ (L ∩ L^∨)` (`ZLattice.DiscriminantGroup L`). The *signed discriminant* of `L` is
```text
D_L = (-1) ^ (finrank ℝ E / 2) * |A_L|
```
(`ZLattice.signedDiscr L`). The definition is unguarded: when `A_L` is infinite, `Nat.card A_L = 0`
gives `D_L = 0`, and when `L` is an integral full lattice of rank `n = finrank ℝ E`, `|A_L|` is the
positive integer `det L = covolume L ^ 2`, so `D_L = (-1) ^ ⌊n / 2⌋ det L` is nonzero with sign
`(-1) ^ ⌊n / 2⌋`.

In even rank `2k`, this is the signed determinant `D_L = (-1)^k det L` of Hecke and Schoeneberg.
Because `⌊n / 2⌋` and `C(n, 2)` have the same parity in every rank `n` (`Nat.even_choose_two_iff`),
`(-1) ^ ⌊n / 2⌋` also equals the quadratic-form sign `(-1) ^ (n (n - 1) / 2)` in all dimensions:
for every integral full lattice `L`, the rational square class of `D_L` is the signed discriminant
`RegularFormClass.signedDiscr` of the ambient rational quadratic form of `ratModel hL`
(`ZLattice.IsIntegral.signedDiscr_rationalFormClass_ratModel`).

For an even full lattice `L` of even rank `2k`, `D_L` is a nonzero discriminant congruent to `0` or
`1` modulo `4` (`ZLattice.IsEven.signedDiscr_modEq_zero_or_one`), so it defines the quadratic
Dirichlet character `TauCeti.kroneckerChar R (signedDiscr L) _ _` of modulus `|D_L| = det L`, whose
value at `-1` is `(-1)^k` (`ZLattice.IsEven.kroneckerChar_signedDiscr_neg_one`). Every integer
coprime to `level L` is coprime to `D_L` (`ZLattice.isCoprime_signedDiscr_of_isCoprime_level`).
In even rank, scaling `L` by `√m` multiplies `D_L` by the square `(m^k)²`, and the product of `D_L`
with the signed discriminant of its Fricke partner `√(level L) • L^∨` is the square
`(level L ^ k)²`; consequently both operations preserve the conductor and primitive character of
`(D_L / ·)`.

At the non-integral boundary, for any `c : ℝ` with `c²` irrational — in particular for
`c = 2 ^ (1 / 4 : ℝ)` — the rank-one lattice `c ℤ ⊆ ℝ` has dual `c⁻¹ ℤ` meeting `c ℤ` only at `0`,
so its discriminant group and every quotient `L^∨ ⧸ (L^∨ ∩ a L^∨ ∩ L)` are infinite and `D_L = 0`.

* `ZLattice.signedDiscr L`: the signed discriminant `(-1) ^ (finrank ℝ E / 2) * |A_L|`.

* `ZLattice.signedDiscr_comap`, `ZLattice.signedDiscr_orthSum_of_even_left`: isometry invariance of
  `D_L`, and multiplicativity `D_{L ⊕ M} = D_L * D_M` when at least one summand has even ambient
  dimension.
* `ZLattice.IsIntegral.signedDiscr_cast`, `ZLattice.IsIntegral.signedDiscr_ne_zero`,
  `ZLattice.IsEven.signedDiscr_eq_one_of_isUnimodular`: for integral full lattices
  `D_L = (-1) ^ ⌊n / 2⌋ det L ≠ 0`, and `D_L = 1` for every even unimodular lattice.
* `ZLattice.IsIntegral.signedDiscr_sqrt_smul`,
  `ZLattice.IsIntegral.mul_signedDiscr_sqrt_level_smul_dual`: for an integral full lattice of rank
  `n` and `m ≠ 0`, `D_{√m • L} = mⁿ D_L`; for an integral lattice in a finite-dimensional space of
  dimension `n`, `D_L * D_{√N • L^∨} = Nⁿ`.
* `ZLattice.IsIntegral.signedDiscr_rationalFormClass_ratModel`,
  `TauCeti.IntegralLattice.signedDiscr_realModel`: comparisons with the rational and real models.
* `ZLattice.isCoprime_signedDiscr_of_isCoprime_level`,
  `ZLattice.IsEven.signedDiscr_modEq_zero_or_one`,
  `ZLattice.IsEven.kroneckerChar_signedDiscr_neg_one`,
  `ZLattice.IsEven.conductor_kroneckerChar_signedDiscr_sqrt_level_smul_dual`: arithmetic properties
  of `D_L` and its Kronecker character `(D_L / ·)`.
* `ZLattice.inf_dual_span_two_rpow_one_quarter`,
  `ZLattice.infinite_discriminantGroup_span_two_rpow_one_quarter`,
  `ZLattice.signedDiscr_span_two_rpow_one_quarter`: the non-integral rank-one boundary example
  `2 ^ (1 / 4 : ℝ) • ℤ ⊆ ℝ`.

* W. Ebeling, *Lattices and Codes*, 3rd ed., Springer, 2013, Chapter 3.
* H. Iwaniec, *Topics in Classical Automorphic Forms*, AMS, 1997, Chapter 10.
* B. Schoeneberg, *Das Verhalten von mehrfachen Thetareihen bei Modulsubstitutionen*, Math. Ann.
  116 (1939), 511–523.
-/

public section

open Module Submodule
open scoped Pointwise RealInnerProductSpace

namespace ZLattice

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-! ### Definition and general properties of the signed discriminant -/

/-- The **signed discriminant** `D_L = (-1) ^ ⌊finrank ℝ E / 2⌋ * |L^∨ ⧸ (L ∩ L^∨)|` of a lattice
`L` in a real inner product space `E`. For an integral full lattice of rank `2k`, this is
`(-1)^k det L`; when `L^∨ ⧸ (L ∩ L^∨)` is infinite, `Nat.card` vanishes and `signedDiscr L = 0`. -/
noncomputable def signedDiscr (L : Submodule ℤ E) : ℤ :=
  (-1) ^ (finrank ℝ E / 2) * Nat.card (DiscriminantGroup L)

theorem signedDiscr_def (L : Submodule ℤ E) :
    signedDiscr L = (-1) ^ (finrank ℝ E / 2) * Nat.card (DiscriminantGroup L) :=
  (rfl)

/-- In an ambient space of even dimension `2k`, `signedDiscr L = (-1)^k * |A_L|`. -/
theorem signedDiscr_of_finrank_eq (L : Submodule ℤ E) {k : ℕ} (hk : finrank ℝ E = 2 * k) :
    signedDiscr L = (-1) ^ k * Nat.card (DiscriminantGroup L) := by
  rw [signedDiscr_def, hk, Nat.mul_div_right k two_pos]

/-- The natural absolute value of the signed discriminant is the order of the discriminant group. -/
@[simp]
theorem natAbs_signedDiscr (L : Submodule ℤ E) :
    (signedDiscr L).natAbs = Nat.card (DiscriminantGroup L) := by
  rw [signedDiscr_def, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow,
    one_mul, Int.natAbs_natCast]

/-- The signed discriminant vanishes if and only if the discriminant group is infinite. -/
@[simp]
theorem signedDiscr_eq_zero_iff {L : Submodule ℤ E} :
    signedDiscr L = 0 ↔ Infinite (DiscriminantGroup L) := by
  rw [← Int.natAbs_eq_zero, natAbs_signedDiscr, Nat.card_eq_zero,
    or_iff_right (@not_isEmpty_of_nonempty (DiscriminantGroup L) ⟨0⟩)]

/-! ### Full integral, unimodular, scaled, and Fricke-partner lattices -/

section FullLattice

variable [FiniteDimensional ℝ E] {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]

/-- The signed discriminant of an integral full lattice is nonzero. -/
theorem IsIntegral.signedDiscr_ne_zero (h : IsIntegral L) : signedDiscr L ≠ 0 := by
  borelize E
  have := h.finite_discriminantGroup
  rw [Ne, signedDiscr_eq_zero_iff, not_infinite_iff_finite]
  exact inferInstance

/-- The sign of the signed discriminant of an integral full lattice is
`(-1) ^ ⌊finrank ℝ E / 2⌋`. -/
theorem IsIntegral.sign_signedDiscr (h : IsIntegral L) :
    (signedDiscr L).sign = (-1) ^ (finrank ℝ E / 2) := by
  borelize E
  have := h.finite_discriminantGroup
  have hpos : (0 : ℤ) < Nat.card (DiscriminantGroup L) := Nat.cast_pos.mpr Nat.card_pos
  rw [signedDiscr_def, Int.sign_mul, Int.sign_eq_one_of_pos hpos, mul_one]
  rcases Nat.even_or_odd' (finrank ℝ E / 2) with ⟨m, hm | hm⟩ <;>
    simp [hm, pow_add, pow_mul]

/-! ### Comparison with the rational and real models -/

/-! ### Level coprimality and the Kronecker character -/

/-- **Every integer coprime to `level L` is coprime to `signedDiscr L`.** -/
theorem isCoprime_signedDiscr_of_isCoprime_level {d : ℤ} (hd : IsCoprime d (level L)) :
    IsCoprime d (signedDiscr L) := by
  rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs_gcd_natAbs, natAbs_signedDiscr,
    ← Nat.coprime_iff_gcd_eq_one]
  refine coprime_card_discriminantGroup_of_coprime_level ?_
  rw [Nat.coprime_iff_gcd_eq_one, ← Int.natAbs_natCast (level L), ← Int.gcd_eq_natAbs_gcd_natAbs]
  exact Int.isCoprime_iff_gcd_eq_one.mp hd

omit [DiscreteTopology L] [IsZLattice ℝ L] in
/-- **The signed discriminant of an even lattice in a space of even dimension is a discriminant**,
congruent to `0` or `1` modulo `4`. For a lattice that does not span the space, the discriminant
group is infinite, so `Nat.card` and the signed discriminant are `0`. -/
theorem IsEven.signedDiscr_modEq_zero_or_one (hL : IsEven L) (hE : Even (finrank ℝ E)) :
    signedDiscr L ≡ 0 [ZMOD 4] ∨ signedDiscr L ≡ 1 [ZMOD 4] := by
  obtain ⟨k, hk⟩ := hE
  rw [signedDiscr_of_finrank_eq L (hk.trans (two_mul k).symm)]
  exact hL.neg_one_pow_mul_card_discriminantGroup_modEq_zero_or_one (hk.trans (two_mul k).symm)

/-- **Parity of the Kronecker character of an even lattice.** For an even full lattice `L` of rank
`2k`, the Kronecker character `(D_L / ·)` takes the value `(-1)^k` at `-1`. -/
theorem IsEven.kroneckerChar_signedDiscr_neg_one (R : Type*) [CommRing R] (hL : IsEven L)
    {k : ℕ} (hk : finrank ℝ E = 2 * k) :
    TauCeti.kroneckerChar R (signedDiscr L)
        (hL.signedDiscr_modEq_zero_or_one ⟨k, hk.trans (two_mul k)⟩)
        hL.isIntegral.signedDiscr_ne_zero (-1) = (-1) ^ k := by
  rw [TauCeti.kroneckerChar_neg_one, hL.isIntegral.sign_signedDiscr, hk,
    Nat.mul_div_right k two_pos, Int.cast_pow, Int.cast_neg, Int.cast_one]

end FullLattice

/-! ### Non-integral rank-one boundary examples -/

section NonIntegralBoundary

end NonIntegralBoundary

end ZLattice

namespace TauCeti.IntegralLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- The signed discriminant of the real model of a positive definite rational lattice `M` is
`(-1) ^ ⌊finrank ℤ M / 2⌋ * M.determinant`. -/
@[simp]
theorem signedDiscr_realModel (M : IntegralLattice V) (hM : M.IsPosDef) :
    ZLattice.signedDiscr (M.realModel hM) = (-1) ^ (Module.finrank ℤ M / 2) * M.determinant := by
  rw [ZLattice.signedDiscr_def, RealModelSpace.finrank_eq, M.natCard_discriminantGroup_realModel hM,
    hM.determinant_eq_card_discriminantGroup]

end TauCeti.IntegralLattice
