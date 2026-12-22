/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Units.Regulator
public import Mathlib.Data.Int.AbsoluteValue
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.NumberTheory.NumberField.Units.Dirichlet
public import TauCeti.NumberTheory.NumberField.Units.Log.Embedding
public import Backport.Patch.Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Backport.Patch.Mathlib.Analysis.Normed.Field.WithAbs
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Backport.Patch.Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Backport.Patch.Mathlib.RingTheory.Trace.Basic
public import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
In unit rank zero the regulator is evaluated exactly. When the unit rank is zero (equivalently,
there is a single infinite place, so the field is `ℚ` or imaginary quadratic), the unit lattice
lives in the zero-dimensional log space, and its covolume is the empty determinant `1`
(`NumberField.Units.regulator_eq_one_of_rank_eq_zero`). Mathlib defines the regulator and proves
it positive (`NumberField.Units.regulator_pos`) but does not evaluate it in the rank-zero case.

For a number field of unit rank one, a unit generating the units modulo torsion computes the
regulator at any infinite place `w` as `w.mult * |Real.log (w u)|`. In particular, at a place
where `1 < w u`, the absolute value can be removed. The multiplicity is essential at a complex
place.

The more general index formula also applies to a unit which does not generate modulo torsion.
It compares its weighted logarithm with the regulator times the subgroup index, using Mathlib's
`NumberField.Units.regOfFamily_div_regulator` and `NumberField.Units.regOfFamily_eq_det`.

In rank one, the norm of a unit's logarithmic embedding equals its weighted absolute logarithm
at any infinite place. This identifies norm comparisons with logarithm comparisons at a chosen
place. The product formula over the two infinite places also forces a unit expanding at one of
them to contract at the other, which controls the remaining conjugates of a unit bounded at a
chosen place.

In every rank, Hadamard's `ℓ¹` bound `Matrix.abs_det_le_prod_sum_abs` bounds the regulator of a
family of units by the product of the `ℓ¹` norms of their logarithmic embeddings
(`TauCeti.NumberField.Units.regOfFamily_le_prod_sum_abs_logEmbedding`), and hence by the product
of the full sums `∑ w, mult w * |log (w u)|` over all infinite places
(`TauCeti.NumberField.Units.regOfFamily_le_prod_sum_mult_mul_abs_log`). A family has the
regulator of `K` as its regulator exactly when it generates the units modulo torsion
(`TauCeti.NumberField.Units.regOfFamily_eq_regulator_iff`), so the same products bound
`regulator K` for every fundamental system. By the product formula, the full sum for a unit is
twice its logarithmic height, so these bounds are the input to the upper bound of the regulator
by the heights of a fundamental system (Bugeaud–Győry, Lemma 1).

For a family `u` of maximal rank, the exponents of `x = ζ * ∏ j, u j ^ e j` with `ζ` a root of
unity are the coordinates of the logarithmic embedding of `x` on the basis `basisOfIsMaxRank`
(`TauCeti.NumberField.Units.basisOfIsMaxRank_repr_logEmbedding`). This extends Mathlib's
`NumberField.Units.fun_eq_repr` from the fundamental system to any family of maximal rank.

* H. Cohen, *A Course in Computational Algebraic Number Theory*, §5.7.
* Y. Bugeaud and K. Győry, Bounds for the solutions of unit equations, *Acta Arith.* **74**
  (1996), 67–80, §3, Lemma 1.
-/

public section

open NumberField NumberField.Units NumberField.InfinitePlace
open scoped NumberField

namespace NumberField.Units

open Module
open NumberField.Units.dirichletUnitTheorem (w₀)

variable (K : Type*) [Field K] [NumberField K]

/-- **The regulator of a number field of unit rank zero is `1`.** When the unit rank is zero,
the unit lattice sits inside the zero-dimensional log space, and the regulator, its covolume,
is the determinant of an empty matrix. -/
@[simp]
theorem regulator_eq_one_of_rank_eq_zero (h : rank K = 0) : regulator K = 1 := by
  classical
  -- A rank-zero field has no infinite place other than the distinguished `w₀`, so the matrix
  -- whose determinant is the regulator is the empty matrix.
  have : IsEmpty {w : InfinitePlace K // w ≠ w₀} := by
    rw [← Fintype.card_eq_zero_iff, ← Fintype.card_congr (equivFinRank K), Fintype.card_fin, h]
  rw [regulator_eq_det', Matrix.det_isEmpty, abs_one]

/-- **The regulator of an imaginary quadratic field is `1`**, the rank-zero case on a
degree-two totally complex field. -/
theorem regulator_eq_one_of_isTotallyComplex_of_finrank_eq_two
    [IsTotallyComplex K] (h : finrank ℚ K = 2) : regulator K = 1 :=
  regulator_eq_one_of_rank_eq_zero K (rank_eq_zero_of_isTotallyComplex_of_finrank_eq_two K h)

end NumberField.Units

namespace TauCeti.NumberField.Units

variable {K : Type*} [Field K] [NumberField K]

end TauCeti.NumberField.Units
