/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Span
public import TauCeti.Algebra.Module.ZLattice.Determinant
public import Backport.Patch.Mathlib.LinearAlgebra.Pi


/-!
For a `ℤ`-submodule `L` of a real vector space `E` and `c : ℝ`, the *scaled lattice* `c • L` is the
image of `L` under multiplication by `c`, Mathlib's pointwise action of `ℝ` on `Submodule ℤ E`.
This file records how the dual, the covolume, the determinant and the integrality, evenness and
unimodularity of a lattice in a real inner product space behave under scaling.

For `c ≠ 0` the lattice `c • L` is the pullback of `L` along the linear automorphism `c⁻¹ • ·`
(`ZLattice.smul_eq_comap`), so a full lattice scales to a full lattice (and a discrete lattice
scales to a discrete lattice for every `c`), with dual `(c • L)^∨ = c⁻¹ • L^∨`, covolume
`|c|ⁿ covolume L` and determinant `c²ⁿ det L` in dimension `n`. A negative scalar gives the same
lattice as its absolute value (`Submodule.neg_smul_eq_smul`).

Scaling is not an invariance of any of the three predicates. The lattice `c • L` is integral
exactly when `c² ⟪x, y⟫ ∈ ℤ` for all `x, y ∈ L` (`ZLattice.isIntegral_smul_iff`), and even exactly
when `c² ‖x‖² ∈ 2ℤ` for all `x ∈ L` (`ZLattice.isEven_smul_iff`). In particular, scaling by `√m`
for a natural number `m` preserves integrality: `√m • L` is integral when `L` is, and even when `L`
is even or when `L` is integral and `m` is even, with `det (√m • L) = mⁿ det L` (and `√m • L` is a
full lattice whenever `L` is full and `m ≠ 0`). Thus `√2 • E₈` is even and integral.

In positive dimension, scaling an integral lattice by `|c| > 1` never produces a unimodular
lattice, since its determinant is `c²ⁿ det L ≥ c²ⁿ > 1`; in particular `√m • L` is not unimodular
for `m > 1`, so `√2 • E₈` is not unimodular. A unimodular lattice scaled by `|c| ≠ 1` is never
unimodular. Positive dimension is needed: the zero lattice of the zero space is even, unimodular
and fixed by every scaling. Scaling *down* can create unimodularity, `(1/√2) • (√2 ℤ) = ℤ`, so the
first statement does not extend to `|c| < 1`.

* `ZLattice.smul_eq_comap`: for `c ≠ 0`, `c • L` is the pullback of `L` along `c⁻¹ • ·`, for real
  scalars and for any division ring of scalars commuting with them, such as `ℂ`.
* `ZLattice.basisSmul`: for `c ≠ 0`, a `ℤ`-basis `b` of `L` gives the `ℤ`-basis `c • b` of `c • L`.
* `ZLattice.exists_forall_ne_zero_lt_norm`: scaling up the integer span of a basis gives full
  lattices all of whose nonzero vectors are longer than a prescribed bound.
* `ZLattice.exists_forall_add_mem_eq_zero_of_isBounded`: a bounded set meets none of its
  translates by the nonzero vectors of such a lattice.
* `ZLattice.dual_smul`: `(c • L)^∨ = c⁻¹ • L^∨` for `c ≠ 0`.
* `ZLattice.covolume_smul`, `ZLattice.det_smul`: `covolume (c • L) = |c|ⁿ covolume L` and
  `det (c • L) = c²ⁿ det L` (for `c = 0` in positive dimension both sides vanish).
* `ZLattice.covolume_natCast_smul`: `covolume (c • L) = cⁿ covolume L` for a natural number `c`.
* `ZLattice.isIntegral_smul_iff`, `ZLattice.isEven_smul_iff`: the exact criteria for `c • L` to be
  integral or even.
* `ZLattice.IsIntegral.sqrt_smul`, `ZLattice.IsEven.sqrt_smul`,
  `ZLattice.IsIntegral.isEven_sqrt_smul`: `√m • L` is integral when `L` is, and even when `L` is
  even or when `L` is integral and `m` is even.
* `ZLattice.det_sqrt_smul`, `ZLattice.IsIntegral.card_discriminantGroup_sqrt_smul`:
  `det (√m • L) = mⁿ det L` (and `|A_{√m • L}| = mⁿ |A_L|` for any integral submodule `L`, where
  `Nat.card` is `0` for an infinite group), and
  `ZLattice.det_sqrt_smul_span_orthonormalBasis`: `det (√m • ℤⁿ) = mⁿ`.
* `ZLattice.IsIntegral.not_isUnimodular_smul`, `ZLattice.IsIntegral.not_isUnimodular_sqrt_smul`,
  `ZLattice.IsUnimodular.not_isUnimodular_smul`: in positive dimension, scaling an integral lattice
  by `|c| > 1`, or a unimodular lattice by `|c| ≠ 1`, does not give a unimodular lattice.

* W. Ebeling, *Lattices and Codes*, 3rd ed., Springer, 2013, Chapter 1.
* J. H. Conway, N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed., Springer, 1999,
  Chapter 2, §2.

The statements and proofs of this file adapt the Tau Ceti formalization in
[TauCeti PR #20860](https://github.com/TauCetiProject/TauCeti/pull/20860) by
@tauceti-ai-for-science.
-/

public section

open Module Submodule MeasureTheory
open scoped Pointwise RealInnerProductSpace

namespace ZLattice

/-! ### Evenness -/

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (L : Submodule ℤ E)

/-- The scaled lattice `c • L` is even exactly when `c² ‖x‖² ∈ 2ℤ` for every `x ∈ L`. -/
theorem isEven_smul_iff (c : ℝ) :
    IsEven (c • L) ↔ ∀ x ∈ L, ∃ m : ℤ, c ^ 2 * ‖x‖ ^ 2 = 2 * m := by
  simp only [isEven_iff, mem_smul_pointwise_iff_exists, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

variable {L}

end Seminormed

/-! ### Scaling as a change of variables -/

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : Submodule ℤ E)

section Scalar

variable {𝕜 : Type*} [DivisionRing 𝕜] [Module 𝕜 E] [ContinuousConstSMul 𝕜 E] [SMulCommClass 𝕜 ℝ E]

/-- For `c ≠ 0`, the scaled lattice `c • L` is the pullback of `L` along the real-linear
automorphism `x ↦ c⁻¹ • x`. The scalar `c` may lie in any division ring acting continuously on `E`
and commuting with the real scalars, such as `ℝ` itself or `ℂ` acting on a complex space. -/
theorem smul_eq_comap {c : 𝕜} (hc : c ≠ 0) :
    c • L = ZLattice.comap ℝ L
      (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)⁻¹ : E ≃L[ℝ] E).toLinearMap := by
  ext x
  rw [← SetLike.mem_coe, coe_pointwise_smul, Set.mem_smul_set_iff_inv_smul_mem₀ hc,
    ← SetLike.mem_coe, coe_comap]
  simp [Units.smul_def]

/-- Scaling a discrete lattice by any scalar gives a discrete lattice. -/
instance [DiscreteTopology L] (c : 𝕜) : DiscreteTopology (c • L : Submodule ℤ E) := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, zero_eq_bot]
    infer_instance
  · rw [smul_eq_comap L hc]
    infer_instance

/-- Scaling a full lattice by a nonzero scalar gives a full lattice. -/
instance [DiscreteTopology L] [IsZLattice ℝ L] (c : 𝕜) [NeZero c] :
    IsZLattice ℝ (c • L : Submodule ℤ E) where
  span_top := by
    rw [smul_eq_comap L (NeZero.ne c)]
    exact IsZLattice.span_top

end Scalar

section Basis

variable {L} {ι : Type*}

end Basis

/-! ### Lattices with long nonzero vectors -/

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [DiscreteTopology L]
  [IsZLattice ℝ L]

/-- Scaling a full lattice by `c` multiplies its covolume by `|c|ⁿ`, where `n` is the dimension of
the space, for any Haar measure. For `c = 0` in positive dimension both sides vanish: the zero
lattice has the whole space as a fundamental domain, of infinite measure. -/
@[simp]
theorem covolume_smul {c : ℝ} (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure] :
    covolume (c • L) μ = |c| ^ finrank ℝ E * covolume L μ := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, abs_zero]
    rcases (finrank ℝ E).eq_zero_or_pos with hE | hE
    · have : Subsingleton E := finrank_zero_iff.mp hE
      rw [hE, pow_zero, one_mul, Subsingleton.elim L 0]
    · have : Nontrivial E := Module.nontrivial_of_finrank_pos hE
      have h : IsAddFundamentalDomain (⊥ : Submodule ℤ E) (Set.univ : Set E) μ :=
        { nullMeasurableSet := .univ
          ae_covers := .of_forall fun x ↦ ⟨0, Set.mem_univ _⟩
          aedisjoint := fun g g' hgg' ↦ (hgg' (Subsingleton.elim g g')).elim }
      have : VAddInvariantMeasure (⊥ : Submodule ℤ E) E μ :=
        (inferInstance : VAddInvariantMeasure (⊥ : Submodule ℤ E).toAddSubgroup E μ)
      rw [zero_pow hE.ne', zero_mul, zero_eq_bot, covolume, h.covolume_eq_volume,
        measure_univ_of_isAddLeftInvariant, ENNReal.toReal_top]
  have hA : ((ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)⁻¹ : E ≃L[ℝ] E) : E →ₗ[ℝ] E) =
      c⁻¹ • LinearMap.id := by
    ext x
    simp [Units.smul_def]
  rw [smul_eq_comap L hc, covolume_comap_continuousLinearEquiv L _ μ, hA, LinearMap.det_smul,
    LinearMap.det_id, mul_one, abs_pow, abs_inv, inv_pow, inv_inv]

/-- Scaling a full lattice by a natural number `c` multiplies its covolume by `cⁿ`, where `n` is
the dimension of the space, for any Haar measure. -/
theorem covolume_natCast_smul (c : ℕ) (μ : Measure E := by volume_tac) [μ.IsAddHaarMeasure] :
    covolume ((c : ℝ) • L) μ = (c : ℝ) ^ finrank ℝ E * covolume L μ := by
  rw [covolume_smul L μ, Nat.abs_cast]

end Normed

/-! ### Duality, integrality and the determinant -/

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (L : Submodule ℤ E)

variable {L}

variable (L) [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [DiscreteTopology L]
  [IsZLattice ℝ L]

/-- Scaling a full lattice by `c` multiplies its determinant by `c²ⁿ`, where `n` is the dimension
of the space. -/
@[simp]
theorem det_smul {c : ℝ} : det (c • L) = c ^ (2 * finrank ℝ E) * det L := by
  rw [det_def, det_def, covolume_smul L volume, mul_pow, ← pow_mul, mul_comm (finrank ℝ E),
    pow_mul, pow_mul, sq_abs]

/-- Scaling a full lattice by `√m`, for a natural number `m`, multiplies its determinant by `mⁿ`,
where `n` is the dimension of the space. -/
theorem det_sqrt_smul {m : ℕ} : det (√(m : ℝ) • L) = m ^ finrank ℝ E * det L := by
  rw [det_smul L, pow_mul, Real.sq_sqrt m.cast_nonneg]

variable {L}


end InnerProductSpace

end ZLattice
