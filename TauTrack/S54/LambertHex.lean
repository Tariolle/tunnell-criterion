
import TauCeti.NumberTheory.MulChar.Orthogonality
import TauCeti.NumberTheory.MulChar.Cyclic
import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauTrack.S54.Level27Series
import TauTrack.S54.Eta16Series
import TauTrack.S54.Modularity32
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Backport.Patch.Mathlib.Algebra.Order.Group.Cyclic
import Backport.Patch.Mathlib.Analysis.Calculus.ContDiff.RCLike
import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Backport.Patch.Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Backport.Patch.Mathlib.CategoryTheory.Endomorphism
import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
import Backport.Patch.Mathlib.Data.Nat.Squarefree
import Backport.Patch.Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Backport.Patch.Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Backport.Patch.Mathlib.RingTheory.FractionalIdeal.Basic
import Backport.Patch.Mathlib.RingTheory.Int.Basic
import Backport.Patch.Mathlib.RingTheory.Localization.NumDen
import Backport.Patch.Mathlib.RingTheory.Trace.Basic
import Backport.Patch.Mathlib.RingTheory.Valuation.ValuativeRel.Basic
import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
With `L = Σ_{N ≥ 1} (Σ_{d ∣ N} χ₋₃(d)) x^N = Σ_{n ≥ 1} χ₋₃(n) xⁿ/(1 − xⁿ)` (`lamHex`):

* `pent_mul_lamHex`: **`P·L = −Σ_k (−1)^k k x^{k(3k−1)/2}`**. This is the logarithmic derivative in
  `z`, at `z = 1`, of Euler's product with a marker,
  `∏ (1 − z x^{3n−2})(1 − z⁻¹ x^{3n−1})(1 − x^{3n}) = Σ (−1)^k z^k x^{k(3k−1)/2}`.
  It is taken on the corpus's finite triple product `Q_M` (`TripleFinite.lean`), a polynomial in
  `z`: the product rule gives the truncated Lambert series (`logDeriv_Q`, `lambert_finite`), the
  closed form of the coefficients gives the two series (`coeff_mul_E`), and `M → ∞` coefficient by
  coefficient.
* `thetaHex_eq`: **`Θ_hex = 1 + 6L`**, from `pent_mul_thetaHex` (`HexCount.lean`).
* `coeff_thetaHex_eq_six_mul`: **the number of points of norm `N ≥ 1` of the hexagonal lattice is
  `6·Σ_{d ∣ N} χ₋₃(d)`**; `card_hex`: as a count of pairs `X² + 3Y² = 4N`.

No modular form, no Sturm bound and no arithmetic of `ℤ[ω]` is used: the count of the lattice is
compared with the divisor sum through the pentagonal numbers.

S56 direction 4 (`docs/S56-PLAN.md`); the author's request of 27 Nov 2026.
-/

open PowerSeries Finset

set_option linter.deprecated false

namespace TauTrack.S54.Lattice

open Triple

/-! ### The logarithmic derivative of the finite triple product -/

/-! ### Geometric series -/

/-- `xⁿ/(1 − xⁿ) = Σ_{m ≥ 1} x^{mn}`. -/
noncomputable def geo (n : ℕ) : ℤ⟦X⟧ := mk fun i ↦ if n ∣ i ∧ i ≠ 0 then 1 else 0

theorem coeff_geo (n i : ℕ) : coeff i (geo n) = if n ∣ i ∧ i ≠ 0 then 1 else 0 := coeff_mk _ _

theorem one_sub_mul_geo {n : ℕ} (hn : 0 < n) : (1 - X ^ n) * geo n = (X : ℤ⟦X⟧) ^ n := by
  ext i
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_X_pow, coeff_geo]
  by_cases hle : n ≤ i
  · rw [if_pos hle, coeff_geo]
    have hd : n ∣ i - n ↔ n ∣ i := by
      constructor
      · intro h
        have := dvd_add h (dvd_refl n)
        rwa [Nat.sub_add_cancel hle] at this
      · intro h
        exact Nat.dvd_sub h (dvd_refl n)
    by_cases hdi : n ∣ i
    · have h0 : i ≠ 0 := by omega
      by_cases hin : i = n
      · have : ¬ (n ∣ i - n ∧ i - n ≠ 0) := by rintro ⟨-, h⟩; omega
        rw [if_pos ⟨hdi, h0⟩, if_neg this, if_pos hin, sub_zero]
      · have : n ∣ i - n ∧ i - n ≠ 0 := ⟨hd.mpr hdi, by omega⟩
        rw [if_pos ⟨hdi, h0⟩, if_pos this, if_neg hin, sub_self]
    · have hin : i ≠ n := by rintro rfl; exact hdi (dvd_refl _)
      have h1 : ¬ (n ∣ i ∧ i ≠ 0) := fun h ↦ hdi h.1
      have h2 : ¬ (n ∣ i - n ∧ i - n ≠ 0) := fun h ↦ hdi (hd.mp h.1)
      rw [if_neg h1, if_neg h2, if_neg hin, sub_zero]
  · rw [if_neg hle]
    have hdi : ¬ (n ∣ i ∧ i ≠ 0) := by
      rintro ⟨h, h0⟩
      exact hle (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) h)
    have hin : i ≠ n := by omega
    rw [if_neg hdi, if_neg hin, sub_zero]

/-! ### The exponent -/

/-! ### Coefficients below `M` -/

end TauTrack.S54.Lattice
