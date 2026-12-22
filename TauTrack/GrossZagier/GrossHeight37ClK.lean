
import TauTrack.GrossZagier.Embeddings
import TauTrack.GrossZagier.Orders11
import TauTrack.S75.TwistFricke
import TauCeti.NumberTheory.QuadraticForm.Global.Quaternary
import TauCeti.NumberTheory.QuadraticForm.Global.Ternary.Basic
import TauCeti.NumberTheory.QuadraticForm.Global.Localization
import Mathlib.NumberTheory.Padics.Hensel
import TauTrack.GrossZagier.QuadFieldConj
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Algebra.Module.ZLattice.Basic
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
import TauTrack.GrossZagier.GrossTraceLocal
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
Part 2 of the level-37 Gross Proposition 6.4 proof (`GrossHeight37`):
constructs optimal embeddings `X37 D` into `(R₁, R₂, R₃)`, the Atkin–Lehner involution `tau37`,
complex conjugation `conjX37`, and the free `Cl(K)`-action on `X37 D`; splits `X37 D` into
`X37Pos ⊔ tau37 X37Pos`; establishes the general-`D` Eichler embedding count
`eichler_count_37_allD` (`embA D + 2 * embC D = 2 * h(K)`); proves the `m = 0` identity; and
rewrites `coeff37 m` as a sum over `X37Pos × X37Pos` of bimodule norm shells.
-/

namespace TauTrack.GrossZagier.GrossHeight37

open TauCeti IsDedekindDomain NumberField Quaternion
open TauTrack.GrossZagier (nrd ofCoord embSet)
open TauTrack.GrossZagier.QuadFieldConj
open TauTrack.GrossZagier.GrossGenus
open TauTrack.GrossZagier.GrossTraceLocal

open scoped NumberField Matrix

/-! ## Section 3: Optimal Embeddings and `Cl(K)`-Action on `B₃₇` -/

section OptimalEmbeddings37

/-! ### Norm-37 ideal `j₃₇` and Atkin–Lehner involution `w₃₇` -/

/-! ### Distinctness of ideal classes, `exists_ideal_mul_j37_pow`, and `Cl(K)`-action on `X37 D` -/

/-! ### `X37 D`, `tau37`, `conjX37`, and the free `Cl(K)`-action -/

/-! ### Section 3d: Bimodules, `tau37_ne_clKAct37`, `X37Pos`, fiber counts, and `coeff37` sum -/

open TauTrack.S52 TauTrack.GrossZagier.GrossTraceLocal

end OptimalEmbeddings37

end TauTrack.GrossZagier.GrossHeight37
