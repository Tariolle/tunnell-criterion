
import TauTrack.S69.F1Lattice
import Mathlib.NumberTheory.ModularForms.LFunction
import TauCeti.NumberTheory.ModularForms.LFunction.Basic
import TauCeti.NumberTheory.ModularForms.LFunction.FunctionalEquation
import TauCeti.NumberTheory.ModularForms.ThetaSeries.RealModel
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Nebentypus
import TauCeti.Algebra.Module.ZLattice.SignedDiscriminant
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeA.Basic
import TauCeti.LinearAlgebra.IntegralLattice.Level
import TauCeti.LinearAlgebra.FiniteBilinearModule.Cyclic
import TauCeti.Algebra.AddCircle
import TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Basic
import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Quadratic
import TauCeti.LinearAlgebra.IntegralLattice.Signature
import TauCeti.LinearAlgebra.IntegralLattice.StandardCoordinates
import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import Mathlib.Order.Lattice.Nat
import TauCeti.LinearAlgebra.IntegralLattice.Even
import TauCeti.LinearAlgebra.IntegralLattice.PosDef.RepresentationNumber
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightOne.Normalized
import TauCeti.NumberTheory.ModularForms.Degeneracy
import TauCeti.NumberTheory.ModularForms.DedekindEta.Nebentypus
import TauTrack.S52.EtaPairForm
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
import TauTrack.S54.Eta32Form
import TauTrack.S56.EulerSigma
import TauTrack.S56.Ladder32Eta
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic
import TauTrack.S69.LocalRankin
import TauTrack.Zeta12.JacobiHecke
import TauTrack.S56.RungEuler
import TauTrack.S56.Ladder27
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.NormNum.LegendreSymbol
import TauTrack.S56.HalfPlaneLifts
import Backport.Patch.Mathlib.Algebra.Order.Group.Cyclic
import Backport.Patch.Mathlib.Algebra.QuadraticAlgebra.Basic
import Backport.Patch.Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Backport.Patch.Mathlib.CategoryTheory.Endomorphism
import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
import Backport.Patch.Mathlib.Data.Nat.Squarefree
import Backport.Patch.Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Backport.Patch.Mathlib.NumberTheory.ModularForms.LFunction
import Backport.Patch.Mathlib.RingTheory.FractionalIdeal.Basic
import Backport.Patch.Mathlib.RingTheory.Int.Basic
import Backport.Patch.Mathlib.RingTheory.Trace.Basic
import Backport.Patch.Mathlib.RingTheory.Valuation.ValuativeRel.Basic


/-!
S69 stage 1(d) (`docs/S69-RANKIN-SELBERG-P.md`, script `scripts/numerics/zeta12_f1_eta.py`). With
`E(z) = Σ_{n ≥ 1} χ₋₃(n) n q^{n²}` and `θ(z) = Σ_{t ∈ ℤ} q^{t²}`, the two eta-quotient identities

  `E(z) = η(3z)²η(12z)²/η(6z)`,   `θ(z) = η(2z)⁵/(η(z)²η(4z)²)`

(`eBlock`, `thBlock`) make the four products of `F1Lattice` eta quotients of weight 2 and level 144:

  `F₁ = E(z)θ(36z)`,  `F₂ = E(4z)θ(9z)`,  `F₃ = E(z)θ(4z)`,  `F₄ = E(4z)θ(z)`.

Each meets the criterion of Newman, Gordon–Hughes and Ligozat (TauCeti `etaQuotientCuspForm`):
`Σ r_δ = 4`, Newman's two congruences mod 24, and a positive order at every cusp. These are the
"admissibility" conditions met in June 2026 (`Fugue/02-threads/composition-algebra.md`,
`eta_compose.py`). The first identity is Jacobi's `P²ψ = 2A₁` (S54 `pent_sq_mul_psi`) with Gauss's
`ψ·P(x²) = 2P(x⁴)²` (S56 `psiTwo_mul_pent`); the second is Gauss's `φ` (S56 `phi_mul_pent`).

So `f₁ = F₁ + 2F₂ + ((w³ + w⁹)/2)(F₃ − F₁ + 2F₄ − 2F₂)` is a cusp form on `Γ₁(144)` whose `n`-th
coefficient is the Hecke theta coefficient `aₙ = Σ_{α primary, Nα = n} ω₁(α)ᾱ`
(`qExpansion_f1Form_coeff`), with `w = e^{2πi/24}`, `w³ + w⁹ = √−2`. The nebentypus of every `F_i`
is `χ₁₂(d) = (3/d)` (`charF_eq`, by multiplicativity of `(δ/d)` in `δ = 2^i3^j`), so
`f₁ ∈ S₂(Γ₀(144), χ₁₂)` (`f1Form_mem_cuspFormCharSpace`). From the libraries: `L(f₁, s) = Σ aₙn^{−s}`
on `Re s > 2`, `L(f₁, ·)` is entire, and Hecke's two-form functional equation at level 144 holds.
-/

open UpperHalfPlane hiding I
open TauCeti TauCeti.ModularForm CongruenceSubgroup Matrix.SpecialLinearGroup
open ModularForm Complex Function PowerSeries
open scoped Real

set_option linter.deprecated false

namespace TauTrack.S69.F1Form

open TauTrack TauTrack.S52 TauTrack.S54 TauTrack.S54.Lattice TauTrack.S56 TauTrack.S69
  TauTrack.S69.F1Lattice

local notation "P" => pentagonalSeries ℤ

/-! ### Power-series identities -/

/-- A lattice series over `Bool` with exponent `0` is the constant `2`. -/
theorem ser_bool : ser (fun _ : Bool ↦ (0 : ℤ)) (fun _ ↦ 1) = C 2 := by
  ext N
  rw [coeff_ser, coeff_C]
  split_ifs with h
  · subst h
    simp [finsum_eq_sum_of_fintype]
  · have : {b : Bool | (0 : ℤ) = (N : ℤ)} = ∅ := by
      ext b
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      omega
    rw [this, finsum_mem_empty]

/-- `ψ = Σ_{u ∈ ℤ} X^{u(u+1)}` is twice `Ψ(x²) = Σ_{k ∈ ℤ} X^{2k(2k−1)}`: `u = 2k − 1` or `u = −2k`. -/
theorem psi_eq_two_psiTwo : psi = C 2 * psiTwo := by
  rw [psiTwo_eq, mul_comm, ← ser_bool,
    ser_mul _ _ _ _ (fun k ↦ mul_nonneg (by norm_num) (pen4_nonneg k)) (fun _ ↦ le_rfl)
      (finFib_mul 2 two_ne_zero finFib_pen4) (fun N ↦ Set.toFinite _), psi]
  symm
  refine ser_embed (fun p : ℤ × Bool ↦ if p.2 then -2 * p.1 else 2 * p.1 - 1) ?_ _ _ _ _
    (finFib_prod _ _ (fun k ↦ mul_nonneg (by norm_num) (pen4_nonneg k)) (fun _ ↦ le_rfl)
      (finFib_mul 2 two_ne_zero finFib_pen4) (fun N ↦ Set.toFinite _)) finFib_ob ?_
    (fun _ ↦ (one_mul 1).symm) ?_
  · rintro ⟨k, b⟩ ⟨k', b'⟩ h
    cases b <;> cases b' <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;>
      simp only [Prod.mk.injEq, reduceCtorEq, and_true, and_false] <;> omega
  · rintro ⟨k, b⟩
    cases b <;> simp only [ob, pen4, Bool.false_eq_true, ↓reduceIte] <;> push_cast <;> ring
  · intro u hu
    exfalso
    rcases Int.emod_two_eq_zero_or_one u with h | h
    · exact hu (-(u / 2), true) (by simp only [↓reduceIte]; omega)
    · exact hu ((u + 1) / 2, false) (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)

/-! ### On the disc -/

/-! ### The two blocks -/

/-! ### The four eta quotients on `Γ₁(144)` -/

/-! ### The `q`-expansions -/

/-! ### `f₁` -/

/-! ### The nebentypus is `χ₁₂` -/

/-! ### The `L`-function from the libraries -/

end TauTrack.S69.F1Form
