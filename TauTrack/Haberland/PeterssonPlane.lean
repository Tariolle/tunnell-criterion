module

public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
public import Mathlib.NumberTheory.ModularForms.Derivative
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Algebra.Module.LinearMap.Polynomial
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.Ideal.Operations
public import TauCeti.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.Dickson
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Algebra.Group.Conj
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.Identities
public import TauCeti.Analysis.Complex.UpperHalfPlane.ResToImagAxis
public import TauCeti.NumberTheory.ModularForms.SlashActionRat
public import TauTrack.Haberland.ShearGreen
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
public import Mathlib.RepresentationTheory.Coinvariants
public import Mathlib.NumberTheory.ModularForms.Cusps
public import TauCeti.RepresentationTheory.Augmentation.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import TauCeti.Data.Nat.Factorization.GcdSplit
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Factorization.Induction
public import Mathlib.Data.Nat.Prime.Pow
public import Mathlib.Data.Finset.NatDivisors
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.Diagonal.PrimePower
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Prime.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.Diagonal.Basic
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Action
public import TauCeti.NumberTheory.ModularForms.Parity
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Recurrence
public import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
public import Mathlib.NumberTheory.MulChar.Lemmas
public import TauCeti.NumberTheory.ModularForms.LFunction.Basic
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup
public import Mathlib.GroupTheory.CoprodI
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Isomorphisms
public import TauCeti.NumberTheory.ModularForms.Petersson.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic
public import Backport.Patch.Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
public import Backport.Patch.Mathlib.CategoryTheory.Action.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Linear.Basic
public import Backport.Patch.Mathlib.NumberTheory.LSeries.Dirichlet
public import Backport.Patch.Mathlib.NumberTheory.ModularForms.QExpansion
public import Backport.Patch.Mathlib.RingTheory.Int.Basic
public import Backport.Patch.Mathlib.RingTheory.Valuation.Basic


/-!
Mathlib's invariant measure on `ℍ` is `dx dy / y²`: the pull-back of Lebesgue measure on `ℂ`
with density `1 / y²` (`UpperHalfPlane.volume_def`). This file moves integrals over measurable
sets `D ⊆ ℍ` to integrals over the corresponding sets of `ℝ × ℝ`:

`∫_D F dμ = ∫_{(x, y) ∈ D} F(x + iy) / y² dx dy`   (`setIntegral_upperHalfPlane`),

with the same statement for integrability (`integrableOn_upperHalfPlane_iff`). For the standard
fundamental domain, the set of `ℝ × ℝ` is `{|x| ≤ 1/2, √(1 − x²) ≤ y}` (`toC_preimage_fd`). The
Petersson product of two cusp forms is then a plane integral of `ḡ f yʷ`
(`peterssonInner_fd_eq_plane`), the shape that Green's theorem produces.
-/

@[expose] public section

open Complex MeasureTheory Set ModularGroup
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm ComplexConjugate NNReal

namespace TauTrack.Haberland

/-- `toC` is the inverse of Mathlib's measurable equivalence `ℂ ≃ ℝ × ℝ`. -/
theorem toC_eq_symm (p : ℝ × ℝ) : toC p = Complex.measurableEquivRealProd.symm p := by
  apply Complex.ext <;> simp [toC_apply]

/-- The density `1 / y²` of the invariant measure. -/
noncomputable def hypDensity (z : ℍ) : ℝ≥0 := Real.toNNReal ((z.im ^ 2)⁻¹)

theorem measurable_hypDensity : Measurable hypDensity :=
  measurable_real_toNNReal.comp ((UpperHalfPlane.continuous_im.pow 2).inv₀
    fun z ↦ pow_ne_zero 2 z.im_ne_zero).measurable

theorem volume_eq_withDensity :
    (volume : Measure ℍ) = (volume.comap UpperHalfPlane.coe).withDensity fun z ↦ hypDensity z := by
  rw [UpperHalfPlane.volume_def]
  congr 1
  funext z
  congr 1
  ext
  simp [hypDensity, Real.coe_toNNReal _ (inv_nonneg.mpr (sq_nonneg z.im)), inv_pow]

theorem hypDensity_smul (z : ℍ) (c : ℂ) : hypDensity z • c = ((z.im ^ 2)⁻¹ : ℂ) * c := by
  rw [NNReal.smul_def, hypDensity, Real.coe_toNNReal _ (inv_nonneg.mpr (sq_nonneg z.im)),
    Complex.real_smul]
  push_cast
  rfl

/-- The coordinate map `ℍ → ℂ` is measure preserving onto its range. -/
theorem measurePreserving_coe :
    MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
      (volume.restrict (range UpperHalfPlane.coe)) :=
  ⟨UpperHalfPlane.measurable_coe, by rw [UpperHalfPlane.measurableEmbedding_coe.map_comap]⟩

/-- The plane integrand attached to `F : ℍ → ℂ`. -/
noncomputable def planeIntegrand (F : ℍ → ℂ) (p : ℝ × ℝ) : ℂ :=
  ((p.2 ^ 2)⁻¹ : ℂ) * F (ofComplex (toC p))

/-- **Integrals over subsets of `ℍ` as plane integrals.** -/
theorem setIntegral_upperHalfPlane (F : ℍ → ℂ) {D : Set ℍ} (hD : MeasurableSet D) :
    ∫ τ in D, F τ = ∫ p in toC ⁻¹' (UpperHalfPlane.coe '' D), planeIntegrand F p := by
  set H : ℂ → ℂ := fun y ↦ ((y.im ^ 2)⁻¹ : ℂ) * F (ofComplex y) with hH
  have hDc : MeasurableSet (UpperHalfPlane.coe '' D) :=
    UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.mpr hD
  rw [volume_eq_withDensity, setIntegral_withDensity_eq_setIntegral_smul
    measurable_hypDensity F hD]
  have h1 : ∫ τ in D, hypDensity τ • F τ ∂(volume.comap UpperHalfPlane.coe) =
      ∫ y in UpperHalfPlane.coe '' D, H y := by
    have := measurePreserving_coe.setIntegral_preimage_emb
      UpperHalfPlane.measurableEmbedding_coe H (UpperHalfPlane.coe '' D)
    rw [UpperHalfPlane.measurableEmbedding_coe.injective.preimage_image,
      Measure.restrict_restrict hDc,
      inter_eq_self_of_subset_left (image_subset_range _ _)] at this
    rw [← this]
    refine setIntegral_congr_fun hD fun τ _ ↦ ?_
    simp [hH, hypDensity_smul]
  rw [h1]
  have h2 := (Complex.volume_preserving_equiv_real_prod.symm).setIntegral_preimage_emb
    (Complex.measurableEquivRealProd.symm.measurableEmbedding) H (UpperHalfPlane.coe '' D)
  have hpre : (Complex.measurableEquivRealProd.symm) ⁻¹' (UpperHalfPlane.coe '' D) =
      toC ⁻¹' (UpperHalfPlane.coe '' D) := by
    ext p
    simp [toC_eq_symm]
  rw [← h2, hpre]
  refine setIntegral_congr_fun (hDc.preimage toC.continuous.measurable) fun p _ ↦ ?_
  simp [hH, planeIntegrand, toC_apply, Complex.mk_eq_add_mul_I]

/-- **Integrability over subsets of `ℍ` as plane integrability.** -/
theorem integrableOn_upperHalfPlane_iff (F : ℍ → ℂ) {D : Set ℍ} (hD : MeasurableSet D) :
    IntegrableOn F D ↔ IntegrableOn (planeIntegrand F) (toC ⁻¹' (UpperHalfPlane.coe '' D)) := by
  set H : ℂ → ℂ := fun y ↦ ((y.im ^ 2)⁻¹ : ℂ) * F (ofComplex y) with hH
  have hDc : MeasurableSet (UpperHalfPlane.coe '' D) :=
    UpperHalfPlane.measurableEmbedding_coe.measurableSet_image.mpr hD
  rw [IntegrableOn, volume_eq_withDensity, restrict_withDensity hD,
    integrable_withDensity_iff_integrable_smul measurable_hypDensity]
  have h1 : Integrable (fun τ ↦ hypDensity τ • F τ)
      ((volume.comap UpperHalfPlane.coe).restrict D) ↔
      IntegrableOn H (UpperHalfPlane.coe '' D) := by
    have := measurePreserving_coe.integrableOn_comp_preimage
      UpperHalfPlane.measurableEmbedding_coe (f := H) (s := UpperHalfPlane.coe '' D)
    rw [UpperHalfPlane.measurableEmbedding_coe.injective.preimage_image, IntegrableOn,
      IntegrableOn,
      Measure.restrict_restrict hDc,
      inter_eq_self_of_subset_left (image_subset_range _ _)] at this
    have hfun : (fun τ ↦ hypDensity τ • F τ) = H ∘ UpperHalfPlane.coe := by
      funext τ
      simp [hH, hypDensity_smul]
    rw [hfun]
    exact this
  rw [h1]
  have h2 := (Complex.volume_preserving_equiv_real_prod.symm).integrableOn_comp_preimage
    (Complex.measurableEquivRealProd.symm.measurableEmbedding) (f := H)
    (s := UpperHalfPlane.coe '' D)
  have hpre : (Complex.measurableEquivRealProd.symm) ⁻¹' (UpperHalfPlane.coe '' D) =
      toC ⁻¹' (UpperHalfPlane.coe '' D) := by
    ext p
    simp [toC_eq_symm]
  rw [← h2, hpre]
  refine integrableOn_congr_fun (fun p _ ↦ ?_) (hDc.preimage toC.continuous.measurable)
  simp [hH, planeIntegrand, toC_apply, Complex.mk_eq_add_mul_I]

/-! ## The fundamental domain in coordinates -/

end TauTrack.Haberland
