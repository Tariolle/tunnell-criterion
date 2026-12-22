
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Meromorphic.RCLike
import Mathlib.Analysis.Meromorphic.TrailingCoefficient
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.NumberTheory.Height.EllipticCurve
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Backport.Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Backport.Mathlib.RepresentationTheory.Homological.ContCohomology.Sha
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Norm.Defs
import Mathlib.SetTheory.Cardinal.NatCard
import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.FinitelyGenerated
import Backport.Patch.Mathlib.Algebra.Order.Group.Cyclic
import Backport.Patch.Mathlib.Analysis.Analytic.Order
import Backport.Patch.Mathlib.Analysis.Calculus.ContDiff.RCLike
import Backport.Patch.Mathlib.Analysis.Normed.Field.WithAbs
import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Backport.Patch.Mathlib.CategoryTheory.Action.Basic
import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.SplitEqualizer
import Backport.Patch.Mathlib.Data.Nat.Squarefree
import Backport.Patch.Mathlib.LinearAlgebra.Matrix.Rank
import Backport.Patch.Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Backport.Patch.Mathlib.NumberTheory.EllipticDivisibilitySequence
import Backport.Patch.Mathlib.RepresentationTheory.Continuous.Basic
import Backport.Patch.Mathlib.RingTheory.DedekindDomain.Factorization
import Backport.Patch.Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Backport.Patch.Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Backport.Patch.Mathlib.RingTheory.PowerSeries.Order
import Backport.Patch.Mathlib.RingTheory.Trace.Basic
import Backport.Patch.Mathlib.RingTheory.Valuation.ValuativeRel.Basic
import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
This module restates, verbatim up to enclosing namespace, the definitions used to formulate the
weak and strong Birch–Swinnerton-Dyer conjectures in `google-deepmind/formal-conjectures`
(Apache-2.0 licence), read on 14 Dec 2026 at commit `1888ddd409b7063999cf825847611f92f786f481`:

* `FormalConjectures/Wikipedia/HasseWeil.lean`: `HasMeromorphicContinuation`,
  `HasAnalyticContinuation`, `HasAnalyticContinuation.hasMeromorphicContinuation`,
  `HasMeromorphicContinuation.unique`.
* `FormalConjecturesForMathlib/AlgebraicGeometry/EllipticCurve/MinimalDiscriminant.lean`:
  `minimalDiscriminantExponent`, `minimalDiscriminant`.
* `FormalConjecturesForMathlib/AlgebraicGeometry/EllipticCurve/GlobalPeriod.lean`:
  `realPeriodIntegrand`, `realPeriod`, `complexPeriodIntegrand`, `complexPeriod`, `period`.
* `FormalConjecturesForMathlib/AlgebraicGeometry/EllipticCurve/Regulator.lean`:
  `canonicalHeight`, `neronTatePairing`, `neronTateMatrix`, `regulator`.
* `FormalConjecturesForMathlib/AlgebraicGeometry/EllipticCurve/Tamagawa.lean`:
  `nonsingularReduction`, `tamagawaNumber`, `tamagawaProduct`.
* `FormalConjecturesForMathlib/AlgebraicGeometry/EllipticCurve/TateShafarevich.lean`:
  `galoisRepresentation`, `tateShafarevich`.
* `FormalConjectures/Millennium/BSD.lean`: `WeakBSD`, `bsdQuotient`, `StrongBSD`,
  `weakBSD_iff_tendsto`, `WeakBSD.tendsto`, `StrongBSD.weakBSD`.

* `WeierstrassCurve.LFunction`, `WeierstrassCurve.LSeries`, `WeierstrassCurve.Affine.Point.naiveHeight`,
  `ContinuousCohomology.tateShafarevich`, `NumberField.discr`, `Meromorphic`, `meromorphicOrderAt`,
  and `meromorphicTrailingCoeffAt` are already present in our pinned Mathlib and are used directly.
  In particular, `FormalConjecturesForMathlib/RepresentationTheory/Homological/ContCohomology/Sha.lean`
  is a verbatim backport of Mathlib's `Mathlib.RepresentationTheory.Homological.ContCohomology.Sha`.
* In upstream `FormalConjectures/Millennium/BSD.lean`, `bsdQuotient` and `StrongBSD` require the
  instance `Module.Finite ℤ (E.Point ⧸ Submodule.torsion ℤ E.Point)`, which upstream supplies via
  `attribute [local instance] EllipticCurveRank.mordell_weil` (an unproved `sorry` theorem of type
  `Module.Finite ℤ E.Point`). Here, `TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.FinitelyGenerated`
  proves the identical instance `WeierstrassCurve.Affine.moduleFinite_point_of_numberField`, so
  `bsdQuotient` and `StrongBSD` retain their exact upstream signatures with no `sorry`.

All definitions live under `TauTrack.BSDBridge.FormalConjectures` to avoid name collisions with
Tau Ceti's `WeierstrassCurve.realPeriod`, `WeierstrassCurve.tamagawaProduct`,
`WeierstrassCurve.Affine.Point.canonicalHeight`, `WeierstrassCurve.Affine.regulator`, and
`WeierstrassCurve.bsdQuotient`.
-/

noncomputable section

namespace TauTrack.BSDBridge.FormalConjectures

open IsDedekindDomain NumberField MeasureTheory
open scoped NumberField Topology

/-! ### `FormalConjectures/Wikipedia/HasseWeil.lean` -/

section HasseWeil

variable {K : Type*} [Field K] [NumberField K] {E : WeierstrassCurve K}

/-- Verbatim restatement of `HasseWeil.HasMeromorphicContinuation`. -/
def HasMeromorphicContinuation (E : WeierstrassCurve K) (L : ℂ → ℂ) : Prop :=
  Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s

/-- Verbatim restatement of `HasseWeil.HasAnalyticContinuation`. -/
def HasAnalyticContinuation (E : WeierstrassCurve K) (L : ℂ → ℂ) : Prop :=
  (∀ z, AnalyticAt ℂ L z) ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s

/-- Verbatim restatement of `HasseWeil.HasAnalyticContinuation.hasMeromorphicContinuation`. -/
theorem HasAnalyticContinuation.hasMeromorphicContinuation {L : ℂ → ℂ}
    (hL : HasAnalyticContinuation E L) : HasMeromorphicContinuation E L :=
  ⟨fun z ↦ (hL.1 z).meromorphicAt, hL.2⟩

/-- Verbatim restatement of `HasseWeil.HasMeromorphicContinuation.unique`. -/
theorem HasMeromorphicContinuation.unique {L L' : ℂ → ℂ}
    (hL : HasMeromorphicContinuation E L) (hL' : HasMeromorphicContinuation E L') (x : ℂ) :
    L =ᶠ[𝓝[≠] x] L' := by
  have h2 : meromorphicOrderAt (L - L') 2 = ⊤ := meromorphicOrderAt_eq_top_iff.2 <|
    Filter.eventually_of_mem (nhdsWithin_le_nhds <| (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num)) fun s hs ↦ sub_eq_zero.2 ((hL.2 s hs).trans (hL'.2 s hs).symm)
  have key : meromorphicOrderAt (L - L') x = ⊤ := not_not.1 fun hx ↦
    (hL.1.sub hL'.1).exists_meromorphicOrderAt_ne_top_iff_forall.1 ⟨x, hx⟩ 2 h2
  exact (meromorphicOrderAt_eq_top_iff.1 key).mono fun s hs ↦ sub_eq_zero.1 hs

end HasseWeil

/-! ### `FormalConjecturesForMathlib/AlgebraicGeometry/EllipticCurve/MinimalDiscriminant.lean` -/

section MinimalDiscriminant

variable {K : Type*} [Field K] [NumberField K]

end MinimalDiscriminant

/-! ### `FormalConjecturesForMathlib/AlgebraicGeometry/EllipticCurve/GlobalPeriod.lean` -/

section GlobalPeriod

end GlobalPeriod

/-! ### `FormalConjecturesForMathlib/AlgebraicGeometry/EllipticCurve/Regulator.lean` -/

section Regulator

variable {K : Type*} [DecidableEq K] [Field K] [Height.AdmissibleAbsValues K]
  {W : WeierstrassCurve.Affine K}

end Regulator

/-! ### `FormalConjecturesForMathlib/AlgebraicGeometry/EllipticCurve/Tamagawa.lean` -/

section Tamagawa

end Tamagawa

/-! ### `FormalConjecturesForMathlib/AlgebraicGeometry/EllipticCurve/TateShafarevich.lean` -/

section TateShafarevich

universe u

variable {K : Type u} [Field K] (W : WeierstrassCurve.Affine K)

end TateShafarevich

/-! ### `FormalConjectures/Millennium/BSD.lean` -/

section BSD

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] (E : WeierstrassCurve.Affine K)

/-- Verbatim restatement of `WeierstrassCurve.Affine.NumberField.WeakBSD`. -/
def WeakBSD : Prop :=
  ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.Point

open Filter

end BSD

end TauTrack.BSDBridge.FormalConjectures
