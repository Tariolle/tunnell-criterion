
import TauTrack.GrossZagier.Embeddings
import TauTrack.Siegel.EvenQuatGram
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.ModularForms.Identities
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import TauCeti.NumberTheory.ModularForms.Degeneracy
import Mathlib.NumberTheory.ModularForms.Discriminant
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteProd
import TauCeti.NumberTheory.ModularForms.SturmBound
import TauCeti.NumberTheory.ModularForms.Norm.Trace
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import Mathlib.NumberTheory.DirichletCharacter.Basic
import TauCeti.Data.Nat.Factorization.GcdSplit
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Prime.Pow
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Algebra.BigOperators.Ring.Finset
import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.Diagonal.PrimePower
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Prime.Basic
import TauCeti.NumberTheory.HeckeRing.GLn.Diagonal.Basic
import TauCeti.NumberTheory.ModularForms.SlashActionRat
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Action
import TauCeti.NumberTheory.ModularForms.Parity
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Recurrence
import TauCeti.NumberTheory.ModularForms.TrivialNebentypus
import TauTrack.LevelEleven.Integral
import TauCeti.NumberTheory.ModularForms.LFunction.Sign
import TauCeti.NumberTheory.ModularForms.LFunction.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import TauCeti.Analysis.Complex.UpperHalfPlane.ResToImagAxis
import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Algebra.Module.LinearMap.Polynomial
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.RepresentationTheory.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Ideal.Operations
import TauCeti.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.InvariantBasisNumber
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Dickson
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Algebra.Group.Conj
import TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.QExpansion
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Diagonal.QExpansion
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Operators
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Inversion
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Cusp
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Basic
import Backport.Patch.Mathlib.Algebra.Order.Group.Cyclic
import Backport.Patch.Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Backport.Patch.Mathlib.CategoryTheory.Endomorphism
import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
import Backport.Patch.Mathlib.NumberTheory.LSeries.Dirichlet
import Backport.Patch.Mathlib.NumberTheory.ModularForms.QExpansion
import Backport.Patch.Mathlib.RingTheory.FractionalIdeal.Basic
import Backport.Patch.Mathlib.RingTheory.Int.Basic
import Backport.Patch.Mathlib.RingTheory.Trace.Basic
import Backport.Patch.Mathlib.RingTheory.Valuation.ValuativeRel.Basic


/-!
`B = (−1, −11)` over `ℚ`, Mathlib's `ℍ[ℚ, −1, 0, −11]`: `i² = −1`, `j² = −11`, `k = ij`, with
reduced norm `nrd q = t² + x² + 11y² + 11z²`. It is ramified exactly at 11 and at infinity. A
maximal order has two left ideal classes, with right orders `O₁ ∋ i` and `O₂ ∋ ω`, `ω³ = 1`.

* `basisO1 = (1, i, (1 + j)/2, (i + k)/2)` and
  `basisO2 = (1, (−2 − i + k)/4, (−1 − 2i + j)/2, (3i + 2j + k)/4)`.
* `O1`, `O2 : Subring B11`: **both lattices are rings** (`ofCoord_mul_O1`, `ofCoord_mul_O2`, by
  their structure constants).
* `two_mul_nrd_O1`, `two_mul_nrd_O2`: **`2·nrd` on `Oᵢ` is the quadratic form of `gram1`,
  `gram2`** (`GrossZagier/Brandt11`). Their determinant `11²` says that the reduced discriminant is
  11, so both orders are maximal (`[memory]`, Vignéras III.5); `gram1` has 4 vectors with
  `Q = 2` (the units `±1, ±i`) and `gram2` has 6 (`±1, ±ω, ±ω²`), so they are not conjugate.
* `two_mul_re_O1`, `two_mul_re_O2`: the reduced trace in coordinates, `2x₀ + x₂` and
  `2x₀ − x₁ − x₂`, the first rows of `gram1` and `gram2`.

The `D`-embeddings into `Oᵢ` are `embSet basisO1 D`, `embSet basisO2 D` (`GrossZagier/Embeddings`),
counted in `GrossPoints11`. The orders are found by `[script]` (`g0/orders11.py`: the order
`ℤ⟨1, i, (1 + j)/2, (i + k)/2⟩` and the right order of a left ideal of norm 2; `g0/mulgen11.py`
for the structure constants). Maximal orders of `B_{p,∞}` are Ibukiyama's and Pizer's
(`[memory]`). No novelty is claimed.

S79 stage G0 (`docs/S79-HEEGNER-PLAN.md`, `GrossZagier/Sheet`).
-/

open Quaternion

namespace TauTrack.GrossZagier


/-! ## The order `O₁` -/

/-! ## The order `O₂` -/

/-! ## Canonical Connecting `(O₁, O₂)`-Ideal `I₁₂` & Coordinate Injectivity -/

namespace Orders11

end Orders11

end TauTrack.GrossZagier
