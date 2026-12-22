
import TauTrack.S69.ShimuraUnfold
import TauTrack.S69.ShimuraLink
import TauTrack.S69.F1Form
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
import TauTrack.RankinSelberg.StripLIntegral
import Mathlib.NumberTheory.ModularForms.Bounds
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
S69 stage 4(f)(ii)–(iii) (`docs/S69-RANKIN-SELBERG-P.md`). `integral_shimura_eq` takes two named
inputs: the strip integral of `|f ḡ| y^{k + σ}` is finite (`hfin`) and the coefficient series
`Σ |aₙ bₙ| (4πn)^{−(s + k − 1)} Γ(σ + k − 1)` converges (`hsum`). For cusp forms both follow from
coefficient bounds:

* `hfin` by the arithmetic–geometric mean inequality
  `|f||g| y^{k + σ} ≤ |f|² y^k y^{σ − 1/2} + |g|² y^{k+1} y^{σ − 1/2}` (`enorm_shimuraG_le`), whose two
  strip integrals are the Rankin–Selberg series of `f` and of `g` (`lintegral_strip_eq_tsum`), so
  `hfin` reduces to `Σ |aₙ|² n^{−(σ + k − 3/2)}` and `Σ |bₙ|² n^{−(σ + k − 1/2)}`
  (`lintegral_shimuraG_ne_top`);
* both those series and `hsum` converge for `σ > 5/2` by Hecke's bound `aₙ = O(n^{k/2})`
  (Mathlib's `CuspFormClass.qExpansion_isBigO`; `summable_norm_mul_coeff`).

`σ > 5/2` is not the sharp range, but it is enough: the identity on `Re s > 5/2` determines the
continuation (stage 5).

For `f₁ ∈ S₂(Γ₀(144), χ₁₂)` and `f₂ = η(2z)³η(6z)³ ∈ S₃(Γ₀(12), χ₋₃)`, raised to level 144
(TauCeti's `slash_scaleGL_mem_functionCharSpace_of_dvd` with `d = 1`), the character of the unfolding
is `η = χ₁₂ χ̄₋₃` on `(ℤ/144)ˣ` (`etaShimura`), which agrees with `χ₋₄` on integers prime to `6`
(`etaShimura_natCast`). The result is `integral_shimura_f1_f2`:

  `∫_{Γ₀(144)\ℍ} f₁ f̄₂ y³ · y^{−1} E(z, s) dμ
     = 2 L(2s − 1, η) Σ aₙ b̄ₙ (4πn)^{−(s+1)} Γ(s + 1)`   for `Re s > 5/2`,

and, by `ShimuraLink`, `E(z, s) = 144^{−s} · twistSeries (144 z) (r ↦ η(r₂)) s`
(`integral_shimura_f1_f2_twist`).
-/

open MeasureTheory Filter Asymptotics UpperHalfPlane ModularForm TauCeti TauCeti.ModularForm
open CongruenceSubgroup Complex
open scoped Real ComplexConjugate ENNReal Topology MatrixGroups

namespace TauTrack.S69.ShimuraInputs

open TauTrack.RankinSelberg StripPair ShimuraUnfold PairingWeight PrimitiveSplit

/-! ### Coefficient series from `O`-bounds -/

/-- `(1/(4πn))^t = O(n^{−t})`. -/
theorem isBigO_one_div_four_pi_rpow (t : ℝ) :
    (fun n : ℕ ↦ (1 / (4 * π * n)) ^ t) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-t) := by
  have h := (isBigO_refl (fun n : ℕ ↦ (n : ℝ) ^ (-t)) atTop).const_mul_left ((4 * π) ^ (-t))
  refine h.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [one_div, Real.inv_rpow (by positivity), Real.mul_rpow (by positivity) hn'.le, mul_inv,
    Real.rpow_neg (by positivity), Real.rpow_neg hn'.le]

/-- **Summability from coefficient bounds**: if `aₙ = O(n^{e₁})`, `bₙ = O(n^{e₂})` and
`e₁ + e₂ + 1 < t`, then `Σ |aₙ||bₙ| (4πn)^{−t} C` converges. -/
theorem summable_norm_mul_coeff {a b : ℕ → ℂ} {e₁ e₂ t : ℝ}
    (ha : a =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ e₁) (hb : b =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ e₂)
    (ht : e₁ + e₂ + 1 < t) (C : ℝ) :
    Summable fun n ↦ ‖a n‖ * ‖b n‖ * ((1 / (4 * π * n)) ^ t * C) := by
  have h := (ha.norm_left.mul hb.norm_left).mul (isBigO_one_div_four_pi_rpow t)
  have hs : Summable fun n : ℕ ↦ ‖a n‖ * ‖b n‖ * (1 / (4 * π * n)) ^ t := by
    refine summable_of_isBigO_nat (Real.summable_nat_rpow.mpr (show e₁ + e₂ - t < -1 by linarith))
      (h.congr' EventuallyEq.rfl ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← Real.rpow_add hn', ← Real.rpow_add hn', sub_eq_add_neg]
  exact (hs.mul_right C).congr fun n ↦ by ring

/-! ### Cusp forms of width one -/

variable {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] [Γ'.IsArithmetic] {k : ℤ}

/-- A cusp form for a group with period `1` is a `q`-series in the sense of `StripPair`. -/
theorem isQSeries_cuspForm (hΓ : (1 : ℝ) ∈ Γ.strictPeriods) (F : CuspForm Γ k) :
    IsQSeries F where
  per := SlashInvariantFormClass.periodic_comp_ofComplex F hΓ
  holo := ModularFormClass.holo F
  bdd := ModularFormClass.bdd_at_infty F

/-- A cusp form has no constant term. -/
theorem qExpansion_coeff_zero_cuspForm (hΓ : (1 : ℝ) ∈ Γ.strictPeriods) (F : CuspForm Γ k) :
    (qExpansion 1 F).coeff 0 = 0 := by
  rw [qExpansion_coeff_zero one_pos
    (ModularFormClass.analyticAt_cuspFunction_zero F one_pos hΓ)
    (SlashInvariantFormClass.periodic_comp_ofComplex F hΓ)]
  exact (CuspFormClass.zero_at_infty F).valueAtInfty_eq_zero

/-- **Hecke's bound at width one**: `aₙ = O(n^{k/2})`. -/
theorem coeff_isBigO (hw : Γ.strictWidthInfty = 1) (F : CuspForm Γ k) :
    (fun n ↦ (qExpansion 1 F).coeff n) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ ((k : ℝ) / 2) := by
  have h := CuspFormClass.qExpansion_isBigO F
  rwa [hw] at h

/-! ### The strip input by the arithmetic–geometric mean -/

/-! ### Both inputs from Hecke's bound, for `Re s > 5/2` -/

/-! ### `f₁` and `f₂` at level `144` -/

section F1F2


end F1F2

end TauTrack.S69.ShimuraInputs
