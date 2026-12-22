/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.FieldTheory.Perfect
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.RingTheory.Valuation.Integers
import Mathlib.GroupTheory.ArchimedeanDensely
public import Backport.Patch.Mathlib.FieldTheory.IntermediateField.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Backport.Patch.Mathlib.RingTheory.Valuation.Basic


/-!
A ring of integers `O` for a valuation `v` on a domain `R` (in the sense of `Valuation.Integers`)
embeds into `R`, so it is a domain.

If `O` is a ring of integers for a valuation `v` on a ring `R` (in the sense of
`Valuation.Integers`) and `R` is perfect, then so is `O`: a `p`-th root of an integral element is
integral, since `v y ^ p ≤ 1` forces `v y ≤ 1`. For instance the ring of integers `𝒪_F` of a
perfect valued field `F` of characteristic `p` is perfect, as is needed to form the Witt vectors
`W(𝒪_F)` with their Teichmüller expansions.

A ring is its own ring of integers for any valuation that is at most `1` everywhere, for instance
a domain for its trivial valuation. So constructions taking a ring of integers, such as the Gauss
valuations on Witt vectors, apply to a perfect field with its trivial valuation.

Multiplication by a unit of valuation one maps the ring of integers `v.integer` onto itself; on a
local field this says that the units of `𝒪[K]` preserve additive Haar measure.

For a ring homomorphism `σ : S → R`, the elements `e` of `S` with `σ e` integral form the ring of
integers of the pulled-back valuation `v.comap σ`. A bound `v (f y) ≤ γ` on the values of a
`σ`-semilinear map `f` on a set persists on the span of that set over this ring, by the ultrametric
inequality.

* `Valuation.Integers.isDomain`: the ring of integers of a domain is a domain.
* `Valuation.Integers.equivInteger`: a ring of integers is isomorphic to the integer subring.
* `Valuation.Integers.perfectRing`: the ring of integers of a perfect ring is perfect.
* `Valuation.Integers.isNontrivial_of_ne_zero_of_not_isUnit`: if the ring of integers of a
  valuation on a field contains a nonzero nonunit, the valuation is nontrivial.
* `Valuation.integers_self_iff`: a ring is the ring of integers of a valuation on it iff the
  valuation is at most `1` everywhere.
* `Valuation.units_smul_integer`: a unit of valuation one maps the ring of integers onto itself.
* `Valuation.map_apply_le_of_mem_span_comap_integer`: a valuation bound on the values of a
  semilinear map on a set holds on its span over the pulled-back ring of integers.
* `Valuation.eventually_pow_mul_mem_integer`, `Valuation.exists_pow_mul_mem_integer`: for a
  `MulArchimedean` value group, sufficiently high powers of a contracting element clear the
  denominators of an element or finite family.
* `Valuation.exists_mul_pow_mul_mem_integer_and_not_forall_pow_mul_mem_integer`: a nonintegral
  finite family has a last nonintegral multiple by powers of a contracting element.
-/

public section

namespace Valuation.Integers

variable {R Γ₀ O : Type*} [CommRing R] [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation R Γ₀}
  [CommRing O] [Algebra O R]

end Valuation.Integers

namespace Valuation

variable {R Γ₀ : Type*} [CommRing R] [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation R Γ₀}

/-- For a valuation into a `MulArchimedean` value group, multiplying any element `x` by
sufficiently high powers of a contracting element `π` (`v π < 1`) lands in `v.integer`. -/
theorem eventually_pow_mul_mem_integer {K Γ₀ : Type*} [Ring K] [LinearOrderedCommGroupWithZero Γ₀]
    [MulArchimedean Γ₀] (v : Valuation K Γ₀) {π : K} (hπ : v π < 1) (x : K) :
    ∀ᶠ n : ℕ in Filter.atTop, π ^ n * x ∈ v.integer := by
  by_cases h0 : v x = 0
  · exact Filter.Eventually.of_forall fun n ↦ by simp [Valuation.mem_integer_iff, h0]
  · obtain ⟨N, hN⟩ := exists_pow_lt₀ hπ (Units.mk0 (v x)⁻¹ (inv_ne_zero h0))
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    rw [Valuation.mem_integer_iff, map_mul, map_pow]
    calc v π ^ n * v x
        ≤ v π ^ N * v x :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right_of_le_one' hπ.le hn) zero_le
      _ ≤ (v x)⁻¹ * v x := mul_le_mul_of_nonneg_right hN.le zero_le
      _ = 1 := inv_mul_cancel₀ h0

end Valuation
