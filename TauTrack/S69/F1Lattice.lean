
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic
import TauTrack.S69.LocalRankin
import TauTrack.Zeta12.JacobiHecke
import TauTrack.S56.RungEuler
import TauTrack.S56.Ladder27
import TauCeti.NumberTheory.MulChar.Orthogonality
import TauCeti.NumberTheory.MulChar.Cyclic
import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity
import TauTrack.S54.Level27Series
import Backport.Patch.Mathlib.Algebra.Order.Group.Cyclic
import Backport.Patch.Mathlib.Algebra.QuadraticAlgebra.Basic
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
S69 stage 1(d) (`docs/S69-RANKIN-SELBERG-P.md`, script `scripts/numerics/zeta12_f1_eta.py`). The
theta series of the Gaussian weight `g₁(α) = ω₁(α)ᾱ` (`ThetaCoeffs.coeffA`) takes values in
`ℤ[ζ₈]`, `ζ₈ = w³`. Its four coordinates in the basis `1, ζ₈, ζ₈², ζ₈³` are lattice series
over `ℤ²` with exponent `a² + b²` (`cSer t`), and

  `C₀ = F₁ + 2F₂`,   `2C₁ = 2C₃ = F₃ − F₁ + 2F₄ − 2F₂`,   `C₂ = 0`,

where, with `E(z) = Σ_{m ∈ ℤ} (3m + 1) q^{(3m+1)²}` (`eSer`) and `θ(z) = Σ_{t ∈ ℤ} q^{t²}` (`phi`),

  `F₁ = E(z)θ(36z)`,  `F₂ = E(4z)θ(9z)`,  `F₃ = E(z)θ(4z)`,  `F₄ = E(4z)θ(z)`.

So `2aₙ = 2c_n(F₁ + 2F₂) + c_n(F₃ − F₁ + 2F₄ − 2F₂)(w³ + w⁹)` (`two_mul_coeffA`), with
`w³ + w⁹ = ζ₈ + ζ₈³ = √−2`: **`f₁ = g + √−2·h`** with `g`, `h` integer combinations of the `F_i`.

**The proof is by symmetry, with no bijection of lattice points.** Every term is a lattice series
over `ℤ²` with exponent `a² + b²`, and a weight of the form `A(a, b)·a + B(a, b)·b` with `A`, `B`
depending only on `a`, `b mod 12` (`tw`). The eight symmetries `(a, b) ↦ (±a, ±b), (±b, ±a)` of
`a² + b²` do not change a lattice series (`ser_comp_symm`), so `8·ser w = ser (Σ_σ w∘σ)`
(`eight_mul_ser`). The averaged weight is again of the same form, with tables `symA`, `symB`; and
the tables of the two sides agree at every residue pair (`decide` over `144` pairs,
`tables_g`, `tables_h1`, `tables_h3`, `tables_c2`).

The products `F_i` are lattice series over `ℤ²` in other coordinates (`(m, t) ↦ (3m + 1, 6t)` for
`F₁`, …); `ser_embed` moves them to `a² + b²`.
-/

open PowerSeries Finset

namespace TauTrack.S69.F1Lattice

open TauTrack.S54 TauTrack.S54.Lattice TauTrack.S56

local notation "ℤ[i]" => GaussianInt

/-! ### Lattice series: sums, symmetries, embeddings -/

section General

variable {ι κ : Type*}

theorem ser_sub {e : ι → ℤ} (hf : FinFib e) (w w' : ι → ℤ) :
    ser e (fun v ↦ w v - w' v) = ser e w - ser e w' := by
  ext N
  rw [map_sub, coeff_ser, coeff_ser, coeff_ser, finsum_mem_eq_finite_toFinset_sum _ (hf _),
    finsum_mem_eq_finite_toFinset_sum _ (hf _), finsum_mem_eq_finite_toFinset_sum _ (hf _),
    sum_sub_distrib]

/-- An injective map that carries the exponent and the weight, the target weight vanishing off
its image, identifies the two lattice series. -/
theorem ser_embed (φ : ι → κ) (hφ : Function.Injective φ) (e : ι → ℤ) (w : ι → ℤ) (e' : κ → ℤ)
    (w' : κ → ℤ) (hf : FinFib e) (hf' : FinFib e') (he : ∀ v, e' (φ v) = e v)
    (hw : ∀ v, w' (φ v) = w v) (h0 : ∀ u, (∀ v, φ v ≠ u) → w' u = 0) : ser e w = ser e' w' := by
  classical
  ext N
  rw [coeff_ser, coeff_ser, finsum_mem_eq_finite_toFinset_sum _ (hf _),
    finsum_mem_eq_finite_toFinset_sum _ (hf' _)]
  refine sum_bij_ne_zero (fun v _ _ ↦ φ v) (fun v hv _ ↦ ?_) (fun v _ _ v' _ _ h ↦ hφ h)
    (fun u hu hne ↦ ?_) (fun v _ _ ↦ (hw v).symm)
  · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hv ⊢
    rw [he, hv]
  · by_contra hc
    push Not at hc
    apply hne
    refine h0 u fun v hv ↦ ?_
    have hmem : v ∈ (hf N).toFinset := by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ← he, hv]
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hu
      exact hu
    exact hc v hmem (by rw [← hw v, hv]; exact hne) hv

end General

/-! ### The exponent `a² + b²` and its eight symmetries -/

/-! ### Weights from tables modulo 12 -/

/-! ### The tables -/

/-! ### The four coordinates as lattice series -/

/-! ### The products `E(dz)θ(d'z)` -/

/-! ### The link with `coeffA` -/

section Link

variable {R : Type*} [CommRing R] (w : R) (hw : w ^ 8 - w ^ 4 + 1 = 0)

end Link

end TauTrack.S69.F1Lattice
