/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.DiscriminantCharacter
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.Translation
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Cusp


/-!
Let `L` be a lattice in a real inner product space `E`, with dual lattice `L^∨ = ZLattice.dual L`
and discriminant group `A_L = L^∨ ⧸ (L ∩ L^∨)` (`ZLattice.DiscriminantGroup L`). The theta series
`θ_{γ+L}` of a translate depends only on the class of `γ` modulo `L`
(`ZLattice.thetaCoset_eq_of_sub_mem`), so the coset theta series descend to a family
`(θ_γ)_{γ ∈ A_L}` indexed by the discriminant group, `ZLattice.thetaCosetClass L`. This descent
needs no hypothesis on `L`. This is the family that the vector-valued inversion law of coset theta
series is stated for. It satisfies `θ_0 = Θ_L` and `θ_{-γ} = θ_γ`; in particular, whenever
`A_L` has an element `γ ≠ -γ`, the family is not linearly independent.

For an even lattice `L` (in arbitrary dimension, without discreteness or fullness), every coset
theta series `θ_γ` (`γ ∈ A_L`) has period `level L` and is invariant under `T ^ level L` in every
weight (`ZLattice.IsEven.thetaCosetClass_slash_T_pow_level`), descending from the
representative-level invariance `ZLattice.IsEven.thetaCoset_slash_T_pow_level`. When `L` is an even
full lattice, the modular translation `T : τ ↦ τ + 1` acts on `θ_γ` with eigenvalue `e(q_L(γ))`
(`ZLattice.IsEven.thetaCosetClass_slash_T`), where `e(q_L(γ))` is
`ZLattice.IsEven.discriminantQuadraticChar`, and `level L` is the least positive exponent killing
all of these eigenvalues (`ZLattice.IsEven.level_dvd_iff_discriminantQuadraticChar_pow_eq_one`).

When `E` is finite-dimensional and `A_L` is finite, splitting `L ⊔ L^∨` into cosets of `L` via
`ZLattice.discriminantGroupEquivQuotientSup` gives `Θ_{L ⊔ L^∨} = ∑_{γ ∈ A_L} θ_γ`
(`ZLattice.thetaSeries_sup_dual_eq_sum`; both sides vanish if `L` is not discrete). When `L` is
integral with finite `A_L` (automatic when `L` is full), `L ⊔ L^∨ = L^∨`, recovering
`Θ_{L^∨} = ∑_{γ ∈ A_L} θ_γ` (`ZLattice.IsIntegral.thetaSeries_dual_eq_sum`).
Conversely, on the imaginary axis `re τ = 0` for discrete `L` with finite `A_L` in
finite-dimensional `E`, sublattice monotonicity yields
`re Θ_{L^∨}(τ) ≤ ∑_{γ ∈ A_L} re θ_γ(τ)` (`ZLattice.re_thetaSeries_dual_le_sum`), with strict
inequality if and only if `L` is not integral
(`ZLattice.re_thetaSeries_dual_lt_sum_iff_not_isIntegral`). Without assuming `L` discrete, the
dual decomposition `Θ_{L^∨} = ∑_{γ ∈ A_L} θ_γ` (both as an equality of functions on `ℍ` and at
any point of the imaginary axis) holds if and only if `L` is integral
(`ZLattice.thetaSeries_dual_eq_sum_iff_isIntegral`,
`ZLattice.thetaSeries_dual_eq_sum_iff_isIntegral_of_re_eq_zero`); in particular, by
`ZLattice.thetaSeries_dual_eq_sum_iff_isIntegral_of_re_eq_zero`, it fails at every point of the
imaginary axis whenever `L^∨ < L`. Whenever `L^∨ ≤ L` the
discriminant group is trivial, so the sum over `A_L` reduces to `θ_0 = Θ_L`
(`ZLattice.finsum_thetaCosetClass_of_dual_le`, `ZLattice.sum_thetaCosetClass_of_dual_le`).
Concretely, for `L = ½ ℤ ⊆ ℝ`
the dual `L^∨ = 2 ℤ` is a proper sublattice of `L`, the discriminant group is trivial, and
`Θ_{2ℤ}(i) ≠ Θ_{½ℤ}(i)` (`ZLattice.thetaSeries_span_two_I_ne_thetaSeries_span_one_half_I`,
`ZLattice.thetaSeries_dual_span_one_half_I_ne_sum`).

* `ZLattice.thetaCosetClass L`: the coset theta series `θ_γ` of a class `γ` of the discriminant
  group of `L`.

* `ZLattice.thetaCosetClass_mk`: `θ_γ` is the theta series of the translate `γ + L`.
* `ZLattice.thetaCosetClass_zero`, `ZLattice.thetaCosetClass_neg`,
  `ZLattice.thetaCosetClass_eq_zero_of_not_discreteTopology`: `θ_0 = Θ_L`, `θ_{-γ} = θ_γ`, and
  `θ_γ = 0` when `L` is not discrete.
* `ZLattice.IsEven.thetaCosetClass_slash_T_pow_level`: `θ_γ` is invariant under `T ^ level L` in
  every weight.
* `ZLattice.IsEven.thetaCosetClass_slash_T`, `ZLattice.IsEven.thetaCosetClass_slash_T_zpow`:
  `θ_γ ∣[k] T ^ n = e(q_L(γ))^n • θ_γ` for an even full lattice `L`.
* `ZLattice.thetaSeries_sup_dual_eq_sum`: in finite-dimensional `E`,
  `Θ_{L ⊔ L^∨} = ∑_{γ ∈ A_L} θ_γ` whenever `A_L` is finite.
* `ZLattice.IsIntegral.thetaSeries_dual_eq_sum`: in finite-dimensional `E`,
  `Θ_{L^∨} = ∑_{γ ∈ A_L} θ_γ` for integral `L` with finite `A_L` (automatic when `L` is full).
* `ZLattice.re_thetaSeries_dual_le_sum`, `ZLattice.re_thetaSeries_dual_lt_sum_iff_not_isIntegral`:
  in finite-dimensional `E`, for discrete `L` with finite `A_L`, on the imaginary axis
  `re Θ_{L^∨}(τ) ≤ ∑_{γ ∈ A_L} re θ_γ(τ)`, with strict inequality iff `L` is not integral.
* `ZLattice.thetaSeries_dual_eq_sum_iff_isIntegral`,
  `ZLattice.thetaSeries_dual_eq_sum_iff_isIntegral_of_re_eq_zero`: in finite-dimensional `E`, for
  any `L` with finite `A_L`, `Θ_{L^∨} = ∑_{γ ∈ A_L} θ_γ` (as functions on `ℍ`, or at any point of
  the imaginary axis) holds if and only if `L` is integral.
* `ZLattice.finsum_thetaCosetClass_of_dual_le`, `ZLattice.sum_thetaCosetClass_of_dual_le`: when
  `L^∨ ≤ L`, the sum of `θ_γ` over `A_L` reduces to `Θ_L`.
* `ZLattice.thetaSeries_span_two_I_ne_thetaSeries_span_one_half_I`,
  `ZLattice.thetaSeries_dual_span_one_half_I_ne_sum`: for `L = ½ ℤ ⊆ ℝ`, `Θ_{2ℤ}(i) ≠ Θ_{½ℤ}(i)`
  and `Θ_{L^∨}(i) ≠ ∑_{γ ∈ A_L} θ_γ(i)`.

* W. Ebeling, *Lattices and Codes*, 3rd ed., Springer, 2013, Chapter 2.
* J.-P. Serre, *A Course in Arithmetic*, Springer, 1973, Chapter VII, §6.
-/

public section

open Complex Submodule
open scoped Pointwise Real ModularForm UpperHalfPlane

namespace ZLattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The coset theta series `θ_γ = θ_{γ+L}` of a class `γ` of the discriminant group
`L^∨ ⧸ (L ∩ L^∨)` of `L`: the theta series `thetaCoset L x` of the translate by any representative
`x ∈ L^∨` of `γ` (`thetaCosetClass_mk`). -/
noncomputable def thetaCosetClass (L : Submodule ℤ E) (γ : DiscriminantGroup L) : ℍ → ℂ :=
  Quotient.liftOn' γ (fun x : dual L => thetaCoset L (x : E)) fun x y h =>
    thetaCoset_eq_of_sub_mem L ((discriminantGroup_mk_eq_mk_iff x y).mp (Quotient.sound' h))

variable (L : Submodule ℤ E)

/-- The coset theta series of the class of `x ∈ L^∨` is the theta series of the translate
`x + L`. -/
@[simp]
theorem thetaCosetClass_mk (x : dual L) :
    thetaCosetClass L (Submodule.Quotient.mk x) = thetaCoset L (x : E) :=
  (rfl)

/-! ### Translation invariance at the level -/

section LevelTranslation

variable {L}

namespace IsEven

end IsEven

end LevelTranslation

/-! ### Coset decomposition and integrality -/

section DualDecomposition

variable {L}

variable [FiniteDimensional ℝ E]

end DualDecomposition

/-! ### Even full lattices -/

section EvenFull

variable [FiniteDimensional ℝ E] [DiscreteTopology L] [IsZLattice ℝ L] {L}

namespace IsEven

end IsEven

end EvenFull

/-! ### Dual contained in the lattice -/

section DualLe

variable {L}

variable [FiniteDimensional ℝ E] [DiscreteTopology L]

end DualLe

/-! ### Non-integral rank-one boundary example -/

section NonIntegralBoundary

end NonIntegralBoundary

end ZLattice
