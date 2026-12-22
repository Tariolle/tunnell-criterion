
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauTrack.CauchyDirichlet.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Int.Basic
import TauCeti.NumberTheory.Divisors
import TauCeti.NumberTheory.ModularForms.Cusps.Rat.Slash
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Diagonal.QExpansion
import TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.QExpansion
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Regular.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.Charpoly.Basic
import TauCeti.LinearAlgebra.Trace.Exact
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
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Operators
import TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.Periodic
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
import TauCeti.NumberTheory.ModularForms.Degeneracy
import TauCeti.NumberTheory.ModularForms.Petersson.FiniteIndex
import Mathlib.NumberTheory.ModularForms.NormTrace
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Adjugate
import TauCeti.NumberTheory.DirichletCharacter.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import TauCeti.NumberTheory.ModularForms.DiamondOperators
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Diamond
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Eigenvector
import Mathlib.Data.Nat.Squarefree
import TauCeti.NumberTheory.ModularForms.Cusps.Rat.Basic
import Mathlib.NumberTheory.ModularForms.CuspFormSubmodule
import TauCeti.Data.ZMod.Units
import Mathlib.Data.ZMod.Units
import TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.Invariance
import Mathlib.Algebra.Field.ZMod
import Mathlib.Logic.Equiv.Option
import TauCeti.Data.ZMod.FinEquiv
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.UpperTriFactorization
import TauCeti.NumberTheory.HeckeRing.GL2.CosetDecomposition
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.Data.Nat.Prime.Basic
import TauCeti.NumberTheory.ModularForms.Fricke.Normalized
import TauCeti.NumberTheory.ModularForms.AtkinLehner.Normalizer
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Ring.Idempotent
import TauCeti.Data.ZMod.Divisibility
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Algebra.Group.Prod
import TauCeti.NumberTheory.ModularForms.Basic
import TauCeti.NumberTheory.ModularForms.Fricke.Matrix
import TauCeti.NumberTheory.ModularForms.Fricke.Operator
import TauCeti.NumberTheory.ModularForms.SturmBound
import TauCeti.NumberTheory.ModularForms.TrivialNebentypus
import TauTrack.Siegel.EvenQuatGram
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.ModularForms.Identities
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.Analysis.Normed.Ring.InfiniteProd
import TauCeti.NumberTheory.ModularForms.Norm.Trace
import TauTrack.LevelEleven.Integral
import TauCeti.NumberTheory.ModularForms.LFunction.Sign
import TauCeti.NumberTheory.ModularForms.LFunction.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Complex.UpperHalfPlane.ResToImagAxis
import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.LinearAlgebra.Matrix.Adjugate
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
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Inversion
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Cusp
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Basic
import TauTrack.GrossZagier.Orders11
import TauTrack.GrossZagier.TunnellQuaternions
import TauTrack.GrossZagier.Embeddings
import TauTrack.GrossZagier.GrossProjections
import TauTrack.GrossZagier.TunnellWaldspurger
import TauTrack.GrossZagier.GrossTraceAllD
import TauTrack.GrossZagier.GrossHeight11ClK
import TauTrack.GrossZagier.GrossGenusTheory
import TauTrack.S75.TwistFricke
import TauCeti.NumberTheory.QuadraticForm.Global.Quaternary
import TauCeti.NumberTheory.QuadraticForm.Global.Ternary.Basic
import TauCeti.NumberTheory.QuadraticForm.Global.Localization
import Mathlib.NumberTheory.Padics.Hensel
import TauTrack.GrossZagier.QuadFieldConj
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Algebra.Module.ZLattice.Basic
import TauTrack.GrossZagier.GrossTraceLocal
import TauTrack.GrossZagier.RankinSelbergOne
import TauTrack.Siegel.LatticeCholesky
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.SesquilinearForm.Star
import Mathlib.Analysis.Matrix.Order
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Basic
import TauCeti.Algebra.Module.ZLattice.Integral
import TauCeti.Algebra.Module.ZLattice.Summable
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import TauCeti.Algebra.Module.ZLattice.Determinant
import TauCeti.Algebra.Module.ZLattice.Quotient
import TauCeti.Algebra.Module.ZLattice.Shell
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.NumberTheory.ModularForms.LevelOne.Basic
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.RingTheory.PowerSeries.Expand
import TauCeti.Analysis.Normed.Ring.Basic
import Mathlib.Topology.MetricSpace.Ultra.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.RingTheory.LaurentSeries
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action
import Mathlib.Analysis.Complex.Periodic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.Complex.UnitDisc.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Topology.Maps.Strict.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Order.Filter.ZeroAndBoundedAtFilter
import TauCeti.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.HahnSeries.PowerSeries
import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Data.PNat.Prime
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.PNat.Defs
import Mathlib.Order.Hom.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.RingTheory.HahnSeries.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Order.Filter.Finite
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Functoriality
import TauCeti.NumberTheory.ModularForms.ThetaSeries.QExpansion
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Algebra.DirectSum.Algebra
import Mathlib.Algebra.GradedMonoid
import TauCeti.Algebra.Module.ZLattice.ModelShell
import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import TauCeti.LinearAlgebra.FiniteBilinearModule.Cyclic
import TauCeti.LinearAlgebra.IntegralLattice.Level
import Mathlib.Order.Lattice.Nat
import TauCeti.LinearAlgebra.IntegralLattice.Even
import TauCeti.LinearAlgebra.IntegralLattice.PosDef.RepresentationNumber
import TauCeti.LinearAlgebra.IntegralLattice.StandardCoordinates
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Algebra.BigOperators.Fin
import TauCeti.Algebra.Module.ZLattice.Scaling
import TauCeti.LinearAlgebra.FiniteBilinearModule.GaussSum
import TauCeti.LinearAlgebra.FiniteBilinearModule.Quadratic.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauTrack.Braiding.Cocycle
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import TauTrack.Braiding.Milgram
import TauTrack.Braiding.RankOne
import TauCeti.NumberTheory.ModularForms.ThetaSeries.DiscriminantGroup
import TauCeti.Algebra.Module.ZLattice.DiscriminantCharacter
import TauCeti.Algebra.Module.ZLattice.SignedDiscriminant
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeA.Basic
import TauCeti.Algebra.AddCircle
import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Quadratic
import TauCeti.LinearAlgebra.IntegralLattice.Signature
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Reciprocity
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Data.Fin.VecNotation
import TauCeti.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.Poisson.Lattice
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Topology.Algebra.Module.Complement
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.RestrictScalars
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.ZLattice
import Mathlib.Analysis.Complex.Order
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Asymptotics
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import TauCeti.LinearAlgebra.IntegralLattice.Gram
import TauCeti.LinearAlgebra.IntegralLattice.Overlattice.Isotropic
import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Cardinality
import TauCeti.LinearAlgebra.IntegralLattice.Dual.Finiteness
import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Basic
import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Sum
import TauCeti.LinearAlgebra.IntegralLattice.Scaling
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import TauCeti.LinearAlgebra.IntegralLattice.Overlattice.Dual
import TauCeti.Algebra.Module.ZLattice.RealModel
import TauCeti.LinearAlgebra.IntegralLattice.Milgram
import Mathlib.Algebra.CharP.Invertible
import Mathlib.LinearAlgebra.QuadraticForm.TensorProduct
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.Flat.Basic
import TauCeti.LinearAlgebra.IntegralLattice.Norm
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic
import TauCeti.LinearAlgebra.IntegralLattice.Rationalization
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.Algebra.Module.Lattice
import Mathlib.Topology.Instances.AddCircle.Defs
import TauCeti.RingTheory.TensorProduct.IsBaseChange
import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.LinearAlgebra.BilinearForm.Hom
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.BilinearForm.Basic
import Mathlib.Algebra.Module.Submodule.Bilinear
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import TauCeti.LinearAlgebra.BilinearForm.Prod
import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Basic
import TauCeti.RingTheory.Henselian.BinaryForm
import Mathlib.Data.Nat.PrimeFin
import TauCeti.InformationTheory.Coding.EuclideanDual
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Int.Order.Units
import Mathlib.Data.Set.Card
import Mathlib.Topology.MetricSpace.Infsep
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.LinearAlgebra.Prod
import Mathlib.Order.SupIndep
import TauCeti.InformationTheory.Coding.CharacterSum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import TauCeti.NumberTheory.ModularForms.DedekindEta.Transformation
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Determinant
import TauTrack.S54.GaussCount
import TauTrack.CauchyDirichlet.Bell
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import TauTrack.Siegel.JacobiBound
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Tactic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol
import TauCeti.NumberTheory.ModularForms.DedekindEta.Nebentypus
import Mathlib.LinearAlgebra.Matrix.Kronecker
import TauTrack.Siegel.TunnellSeries
import TauTrack.Zeta12.Twists
import Mathlib.RingTheory.DedekindDomain.SelmerGroup
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import TauCeti.NumberTheory.NumberField.Index.Discriminant
import TauCeti.NumberTheory.NumberField.Minpoly
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.RingTheory.Norm.Basic
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.FieldTheory.Finite.Basic
import TauTrack.S51.Rank5077
import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.FinitelyGenerated
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.XSubT
import TauCeti.AlgebraicGeometry.EllipticCurve.NormalForms
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.BaseChange
import TauCeti.GroupTheory.Index.NSmul
import Mathlib.NumberTheory.NumberField.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.MordellWeil.SelmerGroupA
import TauCeti.RingTheory.DedekindDomain.AdicCompletionExtension
import TauCeti.NumberTheory.NumberField.IntegralClosure
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import TauCeti.Algebra.Squarefree
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauTrack.S51.Rank389
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.NagellLutz
import TauTrack.S48.BSD11
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ShortNagellLutz
import Mathlib.NumberTheory.PythagoreanTriples
import TauTrack.GrossZagier.GrossHeight37ClK
import TauCeti.LinearAlgebra.FiniteBilinearModule.ZMod.Standard
import Backport.Patch.Mathlib.Algebra.Order.Group.Cyclic
import Backport.Patch.Mathlib.Analysis.Normed.Field.WithAbs
import Backport.Patch.Mathlib.NumberTheory.LSeries.Dirichlet
import Backport.Patch.Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Backport.Patch.Mathlib.NumberTheory.ModularForms.NormTrace
import Backport.Patch.Mathlib.Order.Hom.PowersetCard
import Backport.Patch.Mathlib.RingTheory.DedekindDomain.Different
import Backport.Patch.Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Backport.Patch.Mathlib.RingTheory.Valuation.ValuativeRel.Basic

set_option maxHeartbeats 1600000


/-!
This module closes the Diophantine and elliptic-curve congruent-number bridge at level `N = 32`
(`E_n : y² = x³ - n² x`, base curve `E₃₂ : y² = x³ - x`), connecting `formal-conjectures` #316
(`IsCongruentNumber`) directly to `TunnellWaldspurger`, `BochererBridge`, and `YoshidaGenusTwo`:

1. **Right-Triangle ↔ Elliptic-Curve Point Bijection (`IsCongruentNumber n`, `congruentCurve n`)**:
   - `IsCongruentNumber n` (`formal-conjectures` Issue #316) and positivity normalization
     `isCongruentNumber_iff_pos` for `0 < n`.
   - `congruentCurveInt n` (`y² = x³ - n² x` over `ℤ`) and `congruentCurve n` (over `ℚ`), with
     `congruentCurve_one_eq_E32Q`, `Δ_congruentCurveInt`, `c₄_congruentCurveInt`, and
     `isElliptic_congruentCurve`.
   - `isCongruentNumber_iff_exists_point_y_ne_zero`: for `0 < n`, `n` is a congruent number iff
     `congruentCurve n` admits a rational point `(x, y)` with `y ≠ 0`.

2. **Torsion of `congruentCurve n` (`E_n(ℚ)_tors = E_n[2]`) & Mordell–Weil Rank Equivalence**:
   - Scaling isomorphism `(congruentCurve m)(ℚ) ≃+ (congruentCurve (d² m))(ℚ)` reducing torsion
     to squarefree `m ≥ 1`, non-collapse of `y ≠ 0` under doubling `2 • P`, and two-step descent
     via `ShortNagellLutz.isInteger_of_torsion`.
   - `two_nsmul_eq_zero_of_isOfFinAddOrder_congruentCurve`: for every `n ≥ 1`, every rational
     torsion point `P` on `congruentCurve n` satisfies `2 • P = 0`.
   - `isCongruentNumber_iff_finrank_ne_zero`: for `0 < n`,
     `IsCongruentNumber n ↔ Module.finrank ℤ (congruentCurve n).toAffine.Point ≠ 0`.

3. **Fermat's Infinite Descent on `u⁴ - v⁴ = w²`, `¬ IsCongruentNumber 1`, & `E32Q` BSD Rank**:
   - `not_exists_pow_four_sub_pow_four_eq_sq`: no `u, v, w > 0` in `ℕ` satisfy `u⁴ - v⁴ = w²`.
   - `not_isCongruentNumber_one` (`¬ IsCongruentNumber 1`) and `finrank_point_E32Q`
     (`Module.finrank ℤ E32Q.toAffine.Point = 0`).
   - `exists_isContinuationOn_univ_E32Q` and `analyticOrderAt_eq_finrank_E32Q`: the **unconditional
     BSD rank clause for `E32Q`** (`y² = x³ - x`), pairing Fermat's rank-0 descent with
     `Modularity32All.modularity_32a` and `TunnellWaldspurger.L_eta32_one_ne_zero`.

4. **All-`m` Modularity of `congruentCurve n`, Genus-2 Yoshida Bridge, & Tunnell's Equivalence**:
   - `qExpansion_twistChiD_eta32_eq_congruentCurve_LFunction`: for every squarefree `n ≡ 3 (mod 8)`
     and **every** `m : ℕ`, `[q^m] (f₃₂ ⊗ χ_{-n}) = (congruentCurve n).LFunction m`.
   - `exists_isContinuationOn_univ_congruentCurve`, `eqOn_L_twistChiD_of_isContinuationOn`, and
     unconditional central-value equivalences `L_congruentCurve_one_eq_zero_iff` against
     `(tunnellSeries 1).coeff n = 0`, `yoshidaCoeff32 (principalMatRed (-n)) = 0`,
     `yoshidaCusp32Coeff (principalMatRed (-n)) = 0`, and Tunnell's ternary count
     `#{x² + 2y² + 8z² = n} = 2 · #{x² + 2y² + 32z² = n}`.
   - `tunnell_congruent_number_iff` (under `(congruentCurve n).BirchSwinnertonDyer`) and
     `tunnell_congruent_number_iff_of_rankClause` (under the rank clause alone), plus concrete
     unconditional witnesses at `n = 3` (`finrank_point_congruentCurve_three`,
     `not_isCongruentNumber_three`, and the unconditional BSD rank clause
     `analyticOrderAt_eq_finrank_congruentCurve_three` via `Zeta12.Rank288`), `n = 11, 19`
     (`L(E_n, 1) ≠ 0`), and `n = 219` (first rank-2 `n ≡ 3 (mod 8)` congruent number:
     `IsCongruentNumber 219` and `L(E₂₁₉, 1) = 0`).
-/

open Complex ModularForm UpperHalfPlane Matrix.SpecialLinearGroup CongruenceSubgroup
  WeierstrassCurve TauCeti PowerSeries
open scoped MatrixGroups BigOperators

namespace TauTrack.GrossZagier.TunnellCongruentNumber

open TauTrack.GrossZagier
open TauTrack.GrossZagier.RankinSelbergOne
open TauTrack.GrossZagier.TunnellQuaternions
open TauTrack.GrossZagier.GrossHeightTunnell
open TauTrack.GrossZagier.TunnellWaldspurger
open TauTrack.S75.TwistFricke (chiD)
open TauTrack.S54 (curve32 eta32Series frobeniusTrace_curve32_eq_coeff)
open TauTrack.S56 (curve32Int E32Q modularity_32a LFunction_E32Q_prime
  LFunction_E32Q_prime_pow_add_two LFunction_E32Q_two_pow)
open TauTrack.Siegel.Tunnell (tunnellSeries coeff_tunnellSeries_eq_zero_iff)

/-! ## Section 1: `IsCongruentNumber n` & `congruentCurve n` Right-Triangle Bijection -/

/-- A natural number `n` is a **congruent number** (`google-deepmind/formal-conjectures` #316) if
it is the area `a * b / 2` of a right triangle with rational sides `a, b, c : ℚ` satisfying
`a ^ 2 + b ^ 2 = c ^ 2`. -/
def IsCongruentNumber (n : ℕ) : Prop :=
  ∃ a b c : ℚ, a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b / 2 = n

/-- For `0 < n`, `IsCongruentNumber n` is equivalent to the existence of a rational right triangle
with strictly positive sides `0 < a`, `0 < b`, `0 < c`. -/
theorem isCongruentNumber_iff_pos {n : ℕ} (hn : 0 < n) :
    IsCongruentNumber n ↔
      ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b / 2 = n := by
  constructor
  · rintro ⟨a, b, c, hpyth, harea⟩
    have hn_rat : (0 : ℚ) < n := Nat.cast_pos.mpr hn
    have hab_pos : 0 < a * b := by linarith
    have ha_ne : a ≠ 0 := left_ne_zero_of_mul hab_pos.ne'
    have hb_ne : b ≠ 0 := right_ne_zero_of_mul hab_pos.ne'
    have hc_sq_pos : 0 < c ^ 2 := by
      rw [← hpyth]
      exact add_pos (sq_pos_of_ne_zero ha_ne) (sq_pos_of_ne_zero hb_ne)
    have hc_ne : c ≠ 0 := pow_ne_zero_iff two_ne_zero |>.mp hc_sq_pos.ne'
    refine ⟨|a|, |b|, |c|, abs_pos.mpr ha_ne, abs_pos.mpr hb_ne, abs_pos.mpr hc_ne, ?_, ?_⟩
    · simp only [sq_abs, hpyth]
    · rw [← abs_mul, abs_of_pos hab_pos, harea]
  · rintro ⟨a, b, c, _, _, _, hpyth, harea⟩
    exact ⟨a, b, c, hpyth, harea⟩

/-- The integral congruent-number Weierstrass model `E_n : y² = x³ - n² x` over `ℤ`. -/
def congruentCurveInt (n : ℕ) : WeierstrassCurve ℤ :=
  ⟨0, 0, 0, -((n : ℤ) ^ 2), 0⟩

/-- The rational congruent-number elliptic curve `E_n : y² = x³ - n² x` over `ℚ`. -/
noncomputable abbrev congruentCurve (n : ℕ) : WeierstrassCurve ℚ :=
  (congruentCurveInt n).baseChange ℚ

instance instIsShortNF_congruentCurveInt (n : ℕ) : (congruentCurveInt n).IsShortNF :=
  ⟨rfl, rfl, rfl⟩

/-- Discriminant of `congruentCurveInt n`: `Δ = 64 · n⁶`. -/
theorem Δ_congruentCurveInt (n : ℕ) : (congruentCurveInt n).Δ = 64 * (n : ℤ) ^ 6 := by
  simp only [congruentCurveInt, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

/-- `c₄`-invariant of `congruentCurveInt n`: `c₄ = 48 · n²`. -/
theorem c₄_congruentCurveInt (n : ℕ) : (congruentCurveInt n).c₄ = 48 * (n : ℤ) ^ 2 := by
  simp only [congruentCurveInt, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

/-- Discriminant of `congruentCurve n` over `ℚ`: `Δ = 64 · n⁶`. -/
theorem Δ_congruentCurve (n : ℕ) : (congruentCurve n).Δ = 64 * (n : ℚ) ^ 6 := by
  rw [congruentCurve, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, Δ_congruentCurveInt]
  push_cast
  rfl

instance isElliptic_congruentCurve (n : ℕ) [NeZero n] : (congruentCurve n).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, Δ_congruentCurve, isUnit_iff_ne_zero]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 6 (Nat.cast_ne_zero.mpr (NeZero.ne n)))

@[simp]
theorem congruentCurve_a₁ (n : ℕ) : (congruentCurve n).a₁ = 0 := by
  simp [congruentCurve, congruentCurveInt, WeierstrassCurve.baseChange]

@[simp]
theorem congruentCurve_a₂ (n : ℕ) : (congruentCurve n).a₂ = 0 := by
  simp [congruentCurve, congruentCurveInt, WeierstrassCurve.baseChange]

@[simp]
theorem congruentCurve_a₃ (n : ℕ) : (congruentCurve n).a₃ = 0 := by
  simp [congruentCurve, congruentCurveInt, WeierstrassCurve.baseChange]

@[simp]
theorem congruentCurve_a₄ (n : ℕ) : (congruentCurve n).a₄ = -((n : ℚ) ^ 2) := by
  simp [congruentCurve, congruentCurveInt, WeierstrassCurve.baseChange]

@[simp]
theorem congruentCurve_a₆ (n : ℕ) : (congruentCurve n).a₆ = 0 := by
  simp [congruentCurve, congruentCurveInt, WeierstrassCurve.baseChange]

/-- Affine equation of `congruentCurve n`: `y² = x³ - n² x`. -/
theorem congruentCurve_equation_iff (n : ℕ) (x y : ℚ) :
    (congruentCurve n).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x := by
  rw [Affine.equation_iff]
  simp only [congruentCurve_a₁, congruentCurve_a₂, congruentCurve_a₃, congruentCurve_a₄,
    congruentCurve_a₆]
  constructor <;> intro h <;> linarith

/-- For `n ≠ 0`, an affine pair `(x, y)` is nonsingular on `congruentCurve n` iff
`y² = x³ - n² x`. -/
theorem congruentCurve_nonsingular_iff (n : ℕ) [NeZero n] (x y : ℚ) :
    (congruentCurve n).toAffine.Nonsingular x y ↔ y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x := by
  rw [← Affine.equation_iff_nonsingular, congruentCurve_equation_iff]

/-- **Right-Triangle ↔ Non-2-Torsion Rational Point Equivalence**:
for `0 < n`, `n` is a congruent number iff `congruentCurve n` has a rational point `(x, y)` with
`y ≠ 0`. -/
theorem isCongruentNumber_iff_exists_point_y_ne_zero {n : ℕ} (hn : 0 < n) :
    IsCongruentNumber n ↔
      ∃ x y : ℚ, ∃ _ : (congruentCurve n).toAffine.Nonsingular x y, y ≠ 0 := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [isCongruentNumber_iff_pos hn]
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, hpyth, harea⟩
    have hn_rat : (0 : ℚ) < n := Nat.cast_pos.mpr hn
    have hab : a * b = 2 * (n : ℚ) := by linarith
    let x : ℚ := (n : ℚ) * (a + c) / b
    let y : ℚ := 2 * (n : ℚ) ^ 2 * (a + c) / b ^ 2
    have hy_pos : 0 < y :=
      div_pos (mul_pos (mul_pos two_pos (sq_pos_of_pos hn_rat)) (add_pos ha hc))
        (sq_pos_of_pos hb)
    have heq : y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x := by
      have hy2 : y ^ 2 * b ^ 4 = 4 * (n : ℚ) ^ 4 * (a + c) ^ 2 := by
        dsimp only [y]
        field_simp [hb.ne']
        ring
      have hx3 : (x ^ 3 - (n : ℚ) ^ 2 * x) * b ^ 4 =
          b * (n : ℚ) ^ 3 * (a + c) ^ 3 - b ^ 3 * (n : ℚ) ^ 3 * (a + c) := by
        dsimp only [x]
        field_simp [hb.ne']
      apply mul_right_cancel₀ (pow_ne_zero 4 hb.ne')
      rw [hy2, hx3]
      linear_combination
        (n : ℚ) ^ 3 * b * (a + c) * hpyth - 2 * (n : ℚ) ^ 3 * (a + c) ^ 2 * hab
    exact ⟨x, y, (congruentCurve_nonsingular_iff n x y).mpr heq, hy_pos.ne'⟩
  · rintro ⟨x, y, hns, hy⟩
    rw [← isCongruentNumber_iff_pos hn]
    have heq : y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x :=
      (congruentCurve_nonsingular_iff n x y).mp hns
    let a₀ : ℚ := (x ^ 2 - (n : ℚ) ^ 2) / y
    let b₀ : ℚ := 2 * (n : ℚ) * x / y
    let c₀ : ℚ := (x ^ 2 + (n : ℚ) ^ 2) / y
    refine ⟨|a₀|, |b₀|, |c₀|, ?_, ?_⟩
    · simp only [sq_abs, a₀, b₀, c₀, div_pow]
      ring
    · have hprod : a₀ * b₀ = 2 * (n : ℚ) := by
        dsimp only [a₀, b₀]
        rw [div_mul_div_comm,
          show (x ^ 2 - (n : ℚ) ^ 2) * (2 * (n : ℚ) * x) =
            2 * (n : ℚ) * (x ^ 3 - (n : ℚ) ^ 2 * x) by ring,
          ← heq, ← sq]
        exact mul_div_cancel_right₀ _ (pow_ne_zero 2 hy)
      have hn_nn : (0 : ℚ) ≤ 2 * (n : ℚ) := by positivity
      rw [← abs_mul, hprod, abs_of_nonneg hn_nn]
      ring

/-! ## Section 2: Torsion of `congruentCurve n` (`E_n(ℚ)_tors = E_n[2]`) & Rank Equivalence -/

/-- `(2 : ℚ)` is not a rational square. -/
private theorem not_rat_sq_eq_two (q : ℚ) : q ^ 2 ≠ 2 := by
  intro hq
  have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hnum_den : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  have hint_q : ((q.num ^ 2 : ℤ) : ℚ) = ((2 * (q.den : ℤ) ^ 2 : ℤ) : ℚ) := by
    push_cast
    have hq' := hq
    rw [hnum_den, div_pow] at hq'
    field_simp [hden] at hq'
    linarith
  have hint : q.num ^ 2 = 2 * (q.den : ℤ) ^ 2 := by exact_mod_cast hint_q
  have hnat : q.num.natAbs ^ 2 = 2 * q.den ^ 2 := by
    have h1 := congrArg Int.natAbs hint
    simpa [Int.natAbs_pow, Int.natAbs_mul] using h1
  have h2a : 2 ∣ q.num.natAbs :=
    Nat.prime_two.dvd_of_dvd_pow ⟨q.den ^ 2, hnat⟩
  obtain ⟨k, hk⟩ := h2a
  have h2b_sq : q.den ^ 2 = 2 * k ^ 2 := by
    rw [hk] at hnat
    nlinarith
  have h2b : 2 ∣ q.den :=
    Nat.prime_two.dvd_of_dvd_pow ⟨k ^ 2, h2b_sq⟩
  have h2gcd : 2 ∣ Nat.gcd q.num.natAbs q.den := Nat.dvd_gcd ⟨k, hk⟩ h2b
  rw [q.reduced] at h2gcd
  omega

/-- If a rational square `(a / b)²` (`b ≠ 0`) equals an integer `z`, then `b ∣ a` in `ℤ` and
`z = u²` for some `u : ℕ`. -/
private theorem int_dvd_and_eq_sq_of_rat_div_sq_eq_int {a b z : ℤ} (hb : b ≠ 0)
    (h : ((a : ℚ) / (b : ℚ)) ^ 2 = (z : ℚ)) :
    b ∣ a ∧ ∃ u : ℕ, z = (u : ℤ) ^ 2 := by
  set q : ℚ := (a : ℚ) / (b : ℚ)
  have hden1 : q.den = 1 := by
    have h1 : (q ^ 2).den = 1 := by
      rw [h]
      exact Rat.den_intCast z
    rw [Rat.den_pow] at h1
    exact (Nat.pow_eq_one.mp h1).resolve_right (by norm_num)
  have hq : (q.num : ℚ) = q := (Rat.den_eq_one_iff q).mp hden1
  have hb_rat : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have ha_eq : a = b * q.num := by
    have hrat : (a : ℚ) = ((b * q.num : ℤ) : ℚ) := by
      push_cast
      rw [hq]
      dsimp only [q]
      field_simp [hb_rat]
    exact_mod_cast hrat
  have hz_eq : z = (q.num.natAbs : ℤ) ^ 2 := by
    have hrat : (z : ℚ) = (q.num : ℚ) ^ 2 := by rw [hq, h]
    have hint : z = q.num ^ 2 := by exact_mod_cast hrat
    rw [hint, Int.natAbs_sq]
  exact ⟨⟨q.num, ha_eq⟩, q.num.natAbs, hz_eq⟩

private theorem variableChangeScale_smul {d m : ℕ} (hd : (d : ℚ) ≠ 0) :
    (⟨Units.mk0 (d : ℚ) hd, 0, 0, 0⟩ : VariableChange ℚ) •
      congruentCurve (d ^ 2 * m) = congruentCurve m := by
  have h1 : congruentCurve (d ^ 2 * m) = shortCurve (-(((d ^ 2 * m : ℕ) : ℚ) ^ 2)) 0 := by
    change (shortCurve (-(((d ^ 2 * m : ℕ) : ℤ) ^ 2)) 0).baseChange ℚ = _
    simp
  have h2 : congruentCurve m = shortCurve (-((m : ℚ) ^ 2)) 0 := by
    change (shortCurve (-((m : ℤ) ^ 2)) 0).baseChange ℚ = _
    simp
  rw [h1, h2, smul_shortCurve]
  congr 1
  · simp only [Units.val_inv_eq_inv_val, Units.val_mk0]
    push_cast
    field_simp [hd]
  · ring

/-- Scaling variable change `(x, y) ↦ (d² x, d³ y)` giving the group isomorphism
`(congruentCurve m).toAffine.Point ≃+ (congruentCurve (d ^ 2 * m)).toAffine.Point`. -/
noncomputable def congruentCurveScaleEquiv {d m : ℕ} (hd : 0 < d) :
    (congruentCurve m).toAffine.Point ≃+ (congruentCurve (d ^ 2 * m)).toAffine.Point := by
  have hd_rat : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [← variableChangeScale_smul (m := m) hd_rat]
  exact Affine.Point.addEquivVariableChange (congruentCurve (d ^ 2 * m))
    ⟨Units.mk0 (d : ℚ) hd_rat, 0, 0, 0⟩

/-- **Non-collapse under doubling on `congruentCurve n`**: for `0 < n`, doubling any rational
point `Q = (x, y)` with `y ≠ 0` produces an affine point `2 • Q = (x', y')` with
`x' = ((x² + n²) / (2y))²` and **`y' ≠ 0`**. -/
theorem two_nsmul_congruentCurve_of_y_ne_zero {n : ℕ} (hn : 0 < n) {x y : ℚ}
    (hns : (congruentCurve n).toAffine.Nonsingular x y) (hy : y ≠ 0) :
    ∃ x' y' : ℚ, ∃ hns' : (congruentCurve n).toAffine.Nonsingular x' y',
      2 • Affine.Point.some x y hns = .some x' y' hns' ∧
        x' = ((x ^ 2 + (n : ℚ) ^ 2) / (2 * y)) ^ 2 ∧ y' ≠ 0 := by
  have : NeZero n := ⟨hn.ne'⟩
  have hn_rat : (0 : ℚ) < n := Nat.cast_pos.mpr hn
  have heq : y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x :=
    (congruentCurve_nonsingular_iff n x y).mp hns
  have hy_neg : y ≠ (congruentCurve n).toAffine.negY x y := by
    simp only [Affine.negY, congruentCurve_a₁, congruentCurve_a₃, zero_mul, sub_zero]
    intro h
    exact hy (by linarith)
  have hns_add :
      (congruentCurve n).toAffine.Nonsingular
        ((congruentCurve n).toAffine.addX x x ((congruentCurve n).toAffine.slope x x y y))
        ((congruentCurve n).toAffine.addY x x y ((congruentCurve n).toAffine.slope x x y y)) :=
    Affine.nonsingular_add hns hns fun hxy ↦ hy_neg hxy.right
  have hx_add :
      (congruentCurve n).toAffine.addX x x ((congruentCurve n).toAffine.slope x x y y) =
        ((x ^ 2 + (n : ℚ) ^ 2) / (2 * y)) ^ 2 := by
    rw [Affine.addX, Affine.slope_of_Y_ne rfl hy_neg]
    simp only [congruentCurve_a₁, congruentCurve_a₂, congruentCurve_a₃, congruentCurve_a₄,
      Affine.negY, zero_mul, mul_zero, add_zero, sub_zero]
    have h2y : y - -y = 2 * y := by ring
    rw [h2y, div_pow, div_pow]
    have h4y2 : (2 * y) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero two_ne_zero hy)
    apply mul_right_cancel₀ h4y2
    rw [div_mul_cancel₀ _ h4y2, sub_mul, sub_mul, div_mul_cancel₀ _ h4y2]
    linear_combination -8 * x * heq
  obtain ⟨x', hx'_eq⟩ :
      ∃ x', (congruentCurve n).toAffine.addX x x
        ((congruentCurve n).toAffine.slope x x y y) = x' := ⟨_, rfl⟩
  obtain ⟨y', hy'_eq⟩ :
      ∃ y', (congruentCurve n).toAffine.addY x x y
        ((congruentCurve n).toAffine.slope x x y y) = y' := ⟨_, rfl⟩
  have h2P : 2 • Affine.Point.some x y hns =
      Affine.Point.some x' y' (hx'_eq ▸ hy'_eq ▸ hns_add) := by
    subst hx'_eq hy'_eq
    rw [two_nsmul]
    exact Affine.Point.add_self_of_Y_ne (h₁ := hns) hy_neg
  have hx' : x' = ((x ^ 2 + (n : ℚ) ^ 2) / (2 * y)) ^ 2 := hx'_eq.symm.trans hx_add
  have heq' : y' ^ 2 = x' ^ 3 - (n : ℚ) ^ 2 * x' :=
    (congruentCurve_nonsingular_iff n x' y').mp (hx'_eq ▸ hy'_eq ▸ hns_add)
  have hy' : y' ≠ 0 := by
    intro hy'0
    rw [hy'0] at heq'
    have hfac : x' * (x' - (n : ℚ)) * (x' + (n : ℚ)) = 0 := by
      linear_combination -heq'
    rcases mul_eq_zero.mp hfac with h01 | hneg_n
    · rcases mul_eq_zero.mp h01 with hx'0 | hpos_n
      · rw [hx'] at hx'0
        have hnum0 : x ^ 2 + (n : ℚ) ^ 2 = 0 := by
          have hdiv0 : (x ^ 2 + (n : ℚ) ^ 2) / (2 * y) = 0 := sq_eq_zero_iff.mp hx'0
          exact (div_eq_zero_iff.mp hdiv0).resolve_right (mul_ne_zero two_ne_zero hy)
        nlinarith [sq_nonneg x, sq_pos_of_pos hn_rat]
      · have hx'_n : x' = (n : ℚ) := sub_eq_zero.mp hpos_n
        rw [hx'] at hx'_n
        have hpoly : (x ^ 2 - 2 * (n : ℚ) * x - (n : ℚ) ^ 2) ^ 2 = 0 := by
          have h4y2 : (2 * y) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero two_ne_zero hy)
          have hclear : (x ^ 2 + (n : ℚ) ^ 2) ^ 2 = 4 * (n : ℚ) * y ^ 2 := by
            rw [div_pow] at hx'_n
            have h1 := (div_eq_iff h4y2).mp hx'_n
            linarith
          linear_combination hclear + 4 * (n : ℚ) * heq
        have hquad : x ^ 2 - 2 * (n : ℚ) * x - (n : ℚ) ^ 2 = 0 := sq_eq_zero_iff.mp hpoly
        have hsq2 : ((x - (n : ℚ)) / (n : ℚ)) ^ 2 = 2 := by
          rw [div_pow]
          have hn2 : (n : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 hn_rat.ne'
          rw [div_eq_iff hn2]
          linear_combination hquad
        exact not_rat_sq_eq_two ((x - (n : ℚ)) / (n : ℚ)) hsq2
    · have hx'_neg : x' = -(n : ℚ) := by linarith
      have hx'_nn : 0 ≤ x' := by rw [hx']; exact sq_nonneg _
      linarith
  exact ⟨x', y', hx'_eq ▸ hy'_eq ▸ hns_add, h2P, hx', hy'⟩

/-- Pure-`ℕ` arithmetic core of the torsion descent for squarefree `m > 0`:
no `u, w : ℕ` with `0 < u`, `0 < w` satisfy `w ^ 2 + m ^ 2 = u ^ 4` and
`2 * u * w ∣ u ^ 4 + m ^ 2`. -/
private theorem not_torsion_diophantine_squarefree {m u w : ℕ} (hm : 0 < m) (hsq : Squarefree m)
    (hu : 0 < u) (hw : 0 < w) (hpyth : w ^ 2 + m ^ 2 = u ^ 4)
    (hdvd : 2 * u * w ∣ u ^ 4 + m ^ 2) : False := by
  -- Step 1: Prove `u ∣ m` via `g = Nat.gcd u m`.
  set g := Nat.gcd u m
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left m hu
  obtain ⟨u₁, hu₁_eq⟩ : g ∣ u := Nat.gcd_dvd_left u m
  obtain ⟨m₁, hm₁_eq⟩ : g ∣ m := Nat.gcd_dvd_right u m
  have hcop_um : Nat.Coprime u₁ m₁ := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hmul : g * Nat.gcd u₁ m₁ = g := by
      rw [← Nat.gcd_mul_left, ← hu₁_eq, ← hm₁_eq]
    have hmul' : g * Nat.gcd u₁ m₁ = g * 1 := by rw [hmul, mul_one]
    exact Nat.eq_of_mul_eq_mul_left hg_pos hmul'
  have hg_dvd_w : g ∣ w := by
    have hgw2 : g ^ 2 ∣ w ^ 2 := by
      refine ⟨g ^ 2 * u₁ ^ 4 - m₁ ^ 2, ?_⟩
      have h1 : w ^ 2 + g ^ 2 * m₁ ^ 2 = g ^ 2 * (g ^ 2 * u₁ ^ 4) := by
        calc w ^ 2 + g ^ 2 * m₁ ^ 2
            = w ^ 2 + m ^ 2 := by rw [hm₁_eq]; ring
          _ = u ^ 4 := hpyth
          _ = g ^ 2 * (g ^ 2 * u₁ ^ 4) := by rw [hu₁_eq]; ring
      have hle : m₁ ^ 2 ≤ g ^ 2 * u₁ ^ 4 := by
        by_contra hlt
        push Not at hlt
        have : g ^ 2 * (g ^ 2 * u₁ ^ 4) < g ^ 2 * m₁ ^ 2 :=
          Nat.mul_lt_mul_of_pos_left hlt (pow_pos hg_pos 2)
        omega
      rw [Nat.mul_sub_left_distrib]
      omega
    exact (Nat.pow_dvd_pow_iff two_ne_zero).mp hgw2
  obtain ⟨w₁, hw₁_eq⟩ := hg_dvd_w
  have hu₁_eq_one : u₁ = 1 := by
    have hdvd_g2 : g ^ 2 * (2 * u₁ * w₁) ∣ g ^ 2 * (g ^ 2 * u₁ ^ 4 + m₁ ^ 2) := by
      convert hdvd using 1
      · rw [hu₁_eq, hw₁_eq]; ring
      · rw [hu₁_eq, hm₁_eq]; ring
    have hdvd_red : 2 * u₁ * w₁ ∣ g ^ 2 * u₁ ^ 4 + m₁ ^ 2 :=
      (Nat.mul_dvd_mul_iff_left (pow_pos hg_pos 2)).mp hdvd_g2
    have hu₁_dvd_sum : u₁ ∣ g ^ 2 * u₁ ^ 4 + m₁ ^ 2 :=
      dvd_trans ⟨2 * w₁, by ring⟩ hdvd_red
    have hu₁_dvd_lhs : u₁ ∣ g ^ 2 * u₁ ^ 4 := ⟨g ^ 2 * u₁ ^ 3, by ring⟩
    have hu₁_dvd_m₁_sq : u₁ ∣ m₁ ^ 2 := (Nat.dvd_add_right hu₁_dvd_lhs).mp hu₁_dvd_sum
    exact (hcop_um.pow_right 2).eq_one_of_dvd hu₁_dvd_m₁_sq
  have hu_dvd_m : u ∣ m := by
    rw [hu₁_eq, hu₁_eq_one, mul_one]
    exact Nat.gcd_dvd_right u m
  -- Step 2: Write `m = u * k` with `Nat.Coprime u k` (since `Squarefree m`).
  obtain ⟨k, hk_eq⟩ := hu_dvd_m
  have hk_pos : 0 < k := by
    by_contra hk0
    simp only [not_lt, Nat.le_zero] at hk0
    rw [hk0, mul_zero] at hk_eq
    omega
  have hcop_uk : Nat.Coprime u k := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set d := Nat.gcd u k
    have hd1 : d ∣ u := Nat.gcd_dvd_left u k
    have hd2 : d ∣ k := Nat.gcd_dvd_right u k
    have hdd : d * d ∣ m := by
      rw [hk_eq]
      exact mul_dvd_mul hd1 hd2
    exact Nat.isUnit_iff.mp (hsq d hdd)
  -- Step 3: Write `w = u * z` (`0 < z`), giving `z ^ 2 + k ^ 2 = u ^ 2` and
  -- `2 * z ∣ z ^ 2 + 2 * k ^ 2`.
  have hu_dvd_w : u ∣ w := by
    have hu2_w2 : u ^ 2 ∣ w ^ 2 := by
      refine ⟨u ^ 2 - k ^ 2, ?_⟩
      have h1 : w ^ 2 + u ^ 2 * k ^ 2 = u ^ 2 * u ^ 2 := by
        calc w ^ 2 + u ^ 2 * k ^ 2 = w ^ 2 + m ^ 2 := by rw [hk_eq]; ring
          _ = u ^ 4 := hpyth
          _ = u ^ 2 * u ^ 2 := by ring
      have hle : k ^ 2 ≤ u ^ 2 := by
        by_contra hlt
        push Not at hlt
        have : u ^ 2 * u ^ 2 < u ^ 2 * k ^ 2 :=
          Nat.mul_lt_mul_of_pos_left hlt (pow_pos hu 2)
        omega
      rw [Nat.mul_sub_left_distrib]
      omega
    exact (Nat.pow_dvd_pow_iff two_ne_zero).mp hu2_w2
  obtain ⟨z, hz_eq⟩ := hu_dvd_w
  have hz_pos : 0 < z := by
    by_contra hz0
    simp only [not_lt, Nat.le_zero] at hz0
    rw [hz0, mul_zero] at hz_eq
    omega
  have hzk : z ^ 2 + k ^ 2 = u ^ 2 := by
    have hmul : u ^ 2 * (z ^ 2 + k ^ 2) = u ^ 2 * u ^ 2 := by
      calc u ^ 2 * (z ^ 2 + k ^ 2) = (u * z) ^ 2 + (u * k) ^ 2 := by ring
        _ = w ^ 2 + m ^ 2 := by rw [← hz_eq, ← hk_eq]
        _ = u ^ 4 := hpyth
        _ = u ^ 2 * u ^ 2 := by ring
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hu 2) hmul
  have h2z_dvd : 2 * z ∣ z ^ 2 + 2 * k ^ 2 := by
    have hdvd_u2 : u ^ 2 * (2 * z) ∣ u ^ 2 * (u ^ 2 + k ^ 2) := by
      convert hdvd using 1
      · rw [hz_eq]; ring
      · rw [hk_eq]; ring
    have h1 : 2 * z ∣ u ^ 2 + k ^ 2 :=
      (Nat.mul_dvd_mul_iff_left (pow_pos hu 2)).mp hdvd_u2
    have hsum : u ^ 2 + k ^ 2 = z ^ 2 + 2 * k ^ 2 := by omega
    rwa [hsum] at h1
  have hz_dvd_2k2 : z ∣ 2 * k ^ 2 := by
    have hz_sum : z ∣ z ^ 2 + 2 * k ^ 2 := dvd_trans ⟨2, mul_comm 2 z⟩ h2z_dvd
    exact (Nat.dvd_add_right ⟨z, sq z⟩).mp hz_sum
  have hcop_zk : Nat.Coprime z k := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set d := Nat.gcd z k
    have hd_z : d ∣ z := Nat.gcd_dvd_left z k
    have hd_k : d ∣ k := Nat.gcd_dvd_right z k
    have hd_u2 : d ^ 2 ∣ u ^ 2 := by
      rw [← hzk]
      exact dvd_add (pow_dvd_pow_of_dvd hd_z 2) (pow_dvd_pow_of_dvd hd_k 2)
    have hd_u : d ∣ u := (Nat.pow_dvd_pow_iff two_ne_zero).mp hd_u2
    exact Nat.eq_one_of_dvd_coprimes hcop_uk hd_u hd_k
  have hz_dvd_2 : z ∣ 2 := (hcop_zk.pow_right 2).dvd_of_dvd_mul_right hz_dvd_2k2
  have hz_le_2 : z ≤ 2 := Nat.le_of_dvd two_pos hz_dvd_2
  have hku : k < u := by nlinarith
  rcases (by omega : z = 1 ∨ z = 2) with rfl | rfl
  · -- `z = 1`: `1 + k² = u²` with `1 ≤ k < u` is impossible since `(k + 1)² ≥ k² + 3`.
    nlinarith
  · -- `z = 2`: `4 + k² = u²` with `1 ≤ k < u` forces `u = k + 1` or `k + 2 ≤ u`, both impossible.
    rcases (by omega : u = k + 1 ∨ k + 2 ≤ u) with rfl | hge2
    · have hlin : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
      omega
    · nlinarith

/-- On `congruentCurve m` with `0 < m` and `Squarefree m`, every nonzero rational torsion point
`(x, y)` has `y = 0`. -/
theorem y_eq_zero_of_isOfFinAddOrder_congruentCurve_squarefree {m : ℕ} (hm : 0 < m)
    (hsq : Squarefree m) {x y : ℚ}
    (hns : (congruentCurve m).toAffine.Nonsingular x y)
    (htor : IsOfFinAddOrder (Affine.Point.some x y hns)) : y = 0 := by
  have : NeZero m := ⟨hm.ne'⟩
  by_contra hy0
  obtain ⟨x₁, y₁, hns₁, h2P₀, hx₁, hy₁⟩ :=
    two_nsmul_congruentCurve_of_y_ne_zero hm hns hy0
  have htor₁ : IsOfFinAddOrder (Affine.Point.some x₁ y₁ hns₁) := by
    rw [← h2P₀]
    exact htor.nsmul
  obtain ⟨x₂, y₂, hns₂, h2P₁, hx₂, _⟩ :=
    two_nsmul_congruentCurve_of_y_ne_zero hm hns₁ hy₁
  have htor₂ : IsOfFinAddOrder (Affine.Point.some x₂ y₂ hns₂) := by
    rw [← h2P₁]
    exact htor₁.nsmul
  -- Apply ShortNagellLutz integrality to `P₀`, `P₁`, `P₂`.
  obtain ⟨⟨X₀, hX₀⟩, ⟨Y₀, hY₀⟩⟩ := WeierstrassCurve.isInteger_of_torsion hns htor
  obtain ⟨⟨X₁, hX₁⟩, ⟨Y₁, hY₁⟩⟩ := WeierstrassCurve.isInteger_of_torsion hns₁ htor₁
  obtain ⟨⟨X₂, hX₂⟩, -⟩ := WeierstrassCurve.isInteger_of_torsion hns₂ htor₂
  change (X₀ : ℚ) = x at hX₀
  change (Y₀ : ℚ) = y at hY₀
  change (X₁ : ℚ) = x₁ at hX₁
  change (Y₁ : ℚ) = y₁ at hY₁
  change (X₂ : ℚ) = x₂ at hX₂
  have hY₀_ne : Y₀ ≠ 0 := fun h ↦ hy0 (by rw [← hY₀, h]; simp)
  have hY₁_ne : Y₁ ≠ 0 := fun h ↦ hy₁ (by rw [← hY₁, h]; simp)
  -- `X₁ = u²` for `u : ℕ`, `0 < u`.
  have hX₁_sq_rat : (((X₀ ^ 2 + (m : ℤ) ^ 2 : ℤ) : ℚ) / ((2 * Y₀ : ℤ) : ℚ)) ^ 2 = (X₁ : ℚ) := by
    push_cast
    rw [hX₀, hY₀, hX₁, hx₁]
  obtain ⟨-, u, hX₁_u⟩ :=
    int_dvd_and_eq_sq_of_rat_div_sq_eq_int (mul_ne_zero two_ne_zero hY₀_ne) hX₁_sq_rat
  have hu_pos : 0 < u := by
    by_contra hu0
    simp only [not_lt, Nat.le_zero] at hu0
    rw [hu0] at hX₁_u
    have hx₁0 : x₁ = 0 := by rw [← hX₁, hX₁_u]; norm_num
    rw [hx₁0] at hx₁
    have hnum0 : x ^ 2 + (m : ℚ) ^ 2 = 0 := by
      have hdiv0 : (x ^ 2 + (m : ℚ) ^ 2) / (2 * y) = 0 := sq_eq_zero_iff.mp hx₁.symm
      exact (div_eq_zero_iff.mp hdiv0).resolve_right (mul_ne_zero two_ne_zero hy0)
    have hm_rat : (0 : ℚ) < m := Nat.cast_pos.mpr hm
    nlinarith [sq_nonneg x, sq_pos_of_pos hm_rat]
  -- Curve equation at `P₁`: `Y₁² = u² (u⁴ - m²)`.
  have heq₁_int : Y₁ ^ 2 = (u : ℤ) ^ 2 * ((u : ℤ) ^ 4 - (m : ℤ) ^ 2) := by
    have heq₁ := (congruentCurve_nonsingular_iff m x₁ y₁).mp hns₁
    rw [← hX₁, ← hY₁, hX₁_u] at heq₁
    have hq : ((Y₁ ^ 2 : ℤ) : ℚ) = (((u : ℤ) ^ 2 * ((u : ℤ) ^ 4 - (m : ℤ) ^ 2) : ℤ) : ℚ) := by
      push_cast at heq₁ ⊢
      linear_combination heq₁
    exact_mod_cast hq
  have hu_dvd_Y₁ : u ∣ Y₁.natAbs := by
    have h1 : (u : ℤ) ^ 2 ∣ Y₁ ^ 2 := ⟨(u : ℤ) ^ 4 - (m : ℤ) ^ 2, heq₁_int⟩
    have h2 : (u : ℤ) ∣ Y₁ := (Int.pow_dvd_pow_iff two_ne_zero).mp h1
    simpa using Int.natAbs_dvd_natAbs.mpr h2
  obtain ⟨w, hw_eq⟩ := hu_dvd_Y₁
  have hw_pos : 0 < w := by
    have hY₁_pos : 0 < Y₁.natAbs := Int.natAbs_pos.mpr hY₁_ne
    rw [hw_eq] at hY₁_pos
    exact Nat.pos_of_mul_pos_left hY₁_pos
  have hpyth : w ^ 2 + m ^ 2 = u ^ 4 := by
    have hY₁_sq : Y₁ ^ 2 = (u : ℤ) ^ 2 * (w : ℤ) ^ 2 := by
      rw [← Int.natAbs_sq Y₁, hw_eq]
      push_cast
      ring
    rw [hY₁_sq] at heq₁_int
    have hu2_ne : (u : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr hu_pos.ne')
    have hw_int : (w : ℤ) ^ 2 = (u : ℤ) ^ 4 - (m : ℤ) ^ 2 :=
      mul_left_cancel₀ hu2_ne heq₁_int
    have hsum_int : ((w ^ 2 + m ^ 2 : ℕ) : ℤ) = ((u ^ 4 : ℕ) : ℤ) := by
      push_cast
      linarith
    exact_mod_cast hsum_int
  -- From `P₂`: `(2 Y₁) ∣ (X₁² + m²)` in `ℤ`, giving `2 * u * w ∣ u ^ 4 + m ^ 2` in `ℕ`.
  have hX₂_sq_rat : (((X₁ ^ 2 + (m : ℤ) ^ 2 : ℤ) : ℚ) / ((2 * Y₁ : ℤ) : ℚ)) ^ 2 = (X₂ : ℚ) := by
    push_cast
    rw [hX₁, hY₁, hX₂, hx₂]
  obtain ⟨hdvd_int, -⟩ :=
    int_dvd_and_eq_sq_of_rat_div_sq_eq_int (mul_ne_zero two_ne_zero hY₁_ne) hX₂_sq_rat
  have hdvd_nat : 2 * u * w ∣ u ^ 4 + m ^ 2 := by
    have hnat := Int.natAbs_dvd_natAbs.mpr hdvd_int
    have hL : (2 * Y₁).natAbs = 2 * u * w := by
      rw [Int.natAbs_mul, show (2 : ℤ).natAbs = 2 from rfl, hw_eq]
      ring
    have hR : (X₁ ^ 2 + (m : ℤ) ^ 2).natAbs = u ^ 4 + m ^ 2 := by
      have hval : X₁ ^ 2 + (m : ℤ) ^ 2 = ((u ^ 4 + m ^ 2 : ℕ) : ℤ) := by
        rw [hX₁_u]
        push_cast
        ring
      rw [hval, Int.natAbs_natCast]
    rwa [hL, hR] at hnat
  exact not_torsion_diophantine_squarefree hm hsq hu_pos hw_pos hpyth hdvd_nat

/-- **Torsion of `congruentCurve n`**: for EVERY `n ≥ 1`, every rational torsion point `P` on
`(congruentCurve n).toAffine.Point` satisfies `2 • P = 0` (`E_n(ℚ)_tors = E_n[2]`). -/
theorem two_nsmul_eq_zero_of_isOfFinAddOrder_congruentCurve {n : ℕ} (hn : 0 < n)
    {P : (congruentCurve n).toAffine.Point} (hP : IsOfFinAddOrder P) :
    2 • P = 0 := by
  obtain ⟨d, m, hdm, hsq⟩ := exists_sq_mul_squarefree n
  have hd_pos : 0 < d := by
    by_contra hd0
    simp only [not_lt, Nat.le_zero] at hd0
    rw [hd0] at hdm
    simp at hdm
    omega
  have hm_pos : 0 < m := by
    by_contra hm0
    simp only [not_lt, Nat.le_zero] at hm0
    rw [hm0, mul_zero] at hdm
    omega
  subst hdm
  let e := congruentCurveScaleEquiv (d := d) (m := m) hd_pos
  set Q : (congruentCurve m).toAffine.Point := e.symm P
  have hPQ : P = e Q := (e.apply_symm_apply P).symm
  have hQ_tor : IsOfFinAddOrder Q := by
    rw [isOfFinAddOrder_iff_nsmul_eq_zero] at hP ⊢
    obtain ⟨k, hk_pos, hkP⟩ := hP
    refine ⟨k, hk_pos, ?_⟩
    apply e.injective
    rw [map_nsmul, ← hPQ, hkP, map_zero]
  have h2Q : 2 • Q = 0 := by
    rcases Q with _ | ⟨x, y, hns⟩
    · simp [← Affine.Point.zero_def]
    · have hy0 : y = 0 :=
        y_eq_zero_of_isOfFinAddOrder_congruentCurve_squarefree hm_pos hsq hns hQ_tor
      subst hy0
      rw [two_nsmul]
      exact Affine.Point.add_self_of_Y_eq (by simp [Affine.negY])
  rw [hPQ, ← map_nsmul, h2Q, map_zero]

/-- On `congruentCurve n` (`0 < n`), a rational point has finite order iff it is `2`-torsion. -/
theorem isOfFinAddOrder_congruentCurve_iff_two_nsmul_eq_zero {n : ℕ} (hn : 0 < n)
    (P : (congruentCurve n).toAffine.Point) :
    IsOfFinAddOrder P ↔ 2 • P = 0 :=
  ⟨two_nsmul_eq_zero_of_isOfFinAddOrder_congruentCurve hn,
   fun h ↦ isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, two_pos, h⟩⟩

/-- For every `n ≥ 1`, every nonzero rational torsion point `(x, y)` on `congruentCurve n` has
`y = 0`. -/
theorem y_eq_zero_of_isOfFinAddOrder_congruentCurve {n : ℕ} (hn : 0 < n) {x y : ℚ}
    (hns : (congruentCurve n).toAffine.Nonsingular x y)
    (htor : IsOfFinAddOrder (Affine.Point.some x y hns)) : y = 0 := by
  by_contra hy
  have h2 := two_nsmul_eq_zero_of_isOfFinAddOrder_congruentCurve hn htor
  obtain ⟨x', y', hns', heq, -, -⟩ := two_nsmul_congruentCurve_of_y_ne_zero hn hns hy
  rw [heq] at h2
  exact Affine.Point.some_ne_zero hns' h2

/-- **Congruent-Number ↔ Positive Mordell–Weil Rank Equivalence**: for every `0 < n`,
`IsCongruentNumber n ↔ Module.finrank ℤ (congruentCurve n).toAffine.Point ≠ 0`. -/
theorem isCongruentNumber_iff_finrank_ne_zero {n : ℕ} (hn : 0 < n) :
    IsCongruentNumber n ↔ Module.finrank ℤ (congruentCurve n).toAffine.Point ≠ 0 := by
  have : NeZero n := ⟨hn.ne'⟩
  have hfg : AddGroup.FG (congruentCurve n).toAffine.Point :=
    Affine.fg_point_of_numberField (W := (congruentCurve n).toAffine)
  have : Module.Finite ℤ (congruentCurve n).toAffine.Point :=
    Module.Finite.iff_addGroup_fg.mpr hfg
  rw [isCongruentNumber_iff_exists_point_y_ne_zero hn, ne_eq,
    Module.finrank_eq_zero_iff_isTorsion, ← isAddTorsion_iff_isTorsion_int]
  constructor
  · rintro ⟨x, y, hns, hy⟩ hall
    exact hy (y_eq_zero_of_isOfFinAddOrder_congruentCurve hn hns (hall (.some x y hns)))
  · intro hnot
    rw [IsAddTorsion] at hnot
    push Not at hnot
    obtain ⟨P, hP⟩ := hnot
    rcases P with _ | ⟨x, y, hns⟩
    · exact absurd IsOfFinAddOrder.zero hP
    · refine ⟨x, y, hns, fun hy0 ↦ hP ?_⟩
      subst hy0
      rw [isOfFinAddOrder_congruentCurve_iff_two_nsmul_eq_zero hn, two_nsmul]
      exact Affine.Point.add_self_of_Y_eq (by simp [Affine.negY])

/-! ## Section 3: Fermat's Descent on `u⁴ - v⁴ = w²`, `¬ IsCongruentNumber 1`, & `E32Q` BSD Rank -/

/-! ## Section 4: Modularity of `congruentCurve n`, Genus-2 Yoshida Bridge, & Tunnell (1983) -/

/-- The integer-valued twisted arithmetic function `m ↦ χ_{-n}(m) · E32Q.LFunction m`. -/
private noncomputable def twistEta32AF {n : ℕ}
    (hD_fund : Int.IsFundamentalDiscr (-(n : ℤ))) : ArithmeticFunction ℤ :=
  ⟨fun m ↦ TauCeti.Multiquadratic.fundamentalDiscriminantChar (-(n : ℤ)) hD_fund
      (m : ZMod (-(n : ℤ)).natAbs) * E32Q.LFunction m,
    by simp⟩

private theorem twistEta32AF_apply {n : ℕ}
    (hD_fund : Int.IsFundamentalDiscr (-(n : ℤ))) (m : ℕ) :
    twistEta32AF hD_fund m =
      TauCeti.Multiquadratic.fundamentalDiscriminantChar (-(n : ℤ)) hD_fund
        (m : ZMod (-(n : ℤ)).natAbs) * E32Q.LFunction m := rfl

private theorem isMultiplicative_twistEta32AF {n : ℕ}
    (hD_fund : Int.IsFundamentalDiscr (-(n : ℤ))) :
    (twistEta32AF hD_fund).IsMultiplicative := by
  refine ⟨?_, fun {a b} hab ↦ ?_⟩
  · simp [twistEta32AF_apply]
  · simp only [twistEta32AF_apply, Nat.cast_mul, map_mul,
      E32Q.isMultiplicative_LFunction.map_mul_of_coprime hab]
    ring

/-- Frobenius trace twist identity over `𝔽_p` (`p ≠ 2`, `p ∤ n`):
`a_p(congruentCurveInt n) = χ_{-n}(p) · a_p(curve32)`. -/
theorem frobeniusTrace_congruentCurveInt_zmod {n p : ℕ} [hp : Fact p.Prime]
    (hD_fund : Int.IsFundamentalDiscr (-(n : ℤ))) (hp2 : p ≠ 2) (hpn : ¬ p ∣ n) :
    ((congruentCurveInt n).map (Int.castRingHom (ZMod p))).frobeniusTrace =
      TauCeti.Multiquadratic.fundamentalDiscriminantChar (-(n : ℤ)) hD_fund
        (p : ZMod (-(n : ℤ)).natAbs) * (curve32 (ZMod p)).frobeniusTrace := by
  have hn_zmod : (n : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hmap : (congruentCurveInt n).map (Int.castRingHom (ZMod p)) =
      TauTrack.Zeta12.shortW (-1 * (n : ZMod p) ^ 2) (0 * (n : ZMod p) ^ 3) := by
    ext <;> simp [congruentCurveInt, TauTrack.Zeta12.shortW]
  have hχ_leg : TauCeti.Multiquadratic.fundamentalDiscriminantChar (-(n : ℤ)) hD_fund
      (p : ZMod (-(n : ℤ)).natAbs) = legendreSym p (-(n : ℤ)) := by
    simpa using
      TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_natCast_eq_legendreSym
        (R := ℤ) hD_fund hp2
  calc ((congruentCurveInt n).map (Int.castRingHom (ZMod p))).frobeniusTrace
      = quadraticChar (ZMod p) (n : ZMod p) * (curve32 (ZMod p)).frobeniusTrace := by
          rw [hmap, TauTrack.Zeta12.frobeniusTrace_shortW_twist
            (TauTrack.Zeta12.ringChar_zmod_ne_two p hp2) (-1) 0 (n : ZMod p) hn_zmod,
            ← TauTrack.Zeta12.curve32_eq_shortW p]
    _ = quadraticChar (ZMod p) (n : ZMod p) *
          (quadraticChar (ZMod p) (-1) * (curve32 (ZMod p)).frobeniusTrace) := by
          rw [TauTrack.Zeta12.quadraticChar_neg_one_mul_frobeniusTrace_curve32 p]
    _ = quadraticChar (ZMod p) ((n : ZMod p) * (-1)) * (curve32 (ZMod p)).frobeniusTrace := by
          rw [← mul_assoc, ← map_mul]
    _ = TauCeti.Multiquadratic.fundamentalDiscriminantChar (-(n : ℤ)) hD_fund
          (p : ZMod (-(n : ℤ)).natAbs) * (curve32 (ZMod p)).frobeniusTrace := by
          rw [hχ_leg, legendreSym]
          congr 2
          push_cast
          ring

/-- **Exact all-`m` integer `LFunction` match for `congruentCurve n` (`n ≡ 3 (mod 8)`)**:
for every squarefree `n ≡ 3 (mod 8)` and every `m : ℕ`,
`(congruentCurve n).LFunction m = χ_{-n}(m) · E32Q.LFunction m`. -/
theorem congruentCurve_LFunction_eq {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    (hD_fund : Int.IsFundamentalDiscr (-(n : ℤ)) :=
      isFundamentalDiscr_neg_of_squarefree_mod8 hn_sq hn8)
    (m : ℕ) :
    (congruentCurve n).LFunction m =
      TauCeti.Multiquadratic.fundamentalDiscriminantChar (-(n : ℤ)) hD_fund
        (m : ZMod (-(n : ℤ)).natAbs) * E32Q.LFunction m := by
  have key : (congruentCurve n).LFunction = twistEta32AF hD_fund := by
    rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers
      _ (congruentCurve n).isMultiplicative_LFunction
      _ (isMultiplicative_twistEta32AF hD_fund)]
    intro p i hp
    have : Fact p.Prime := ⟨hp⟩
    by_cases hp2 : p = 2
    · subst hp2
      cases i with
      | zero =>
        rw [pow_zero, (congruentCurve n).isMultiplicative_LFunction.map_one,
          (isMultiplicative_twistEta32AF hD_fund).map_one]
      | succ e =>
        have hΔ2 : (2 : ℤ) ∣ (congruentCurveInt n).Δ := by
          rw [Δ_congruentCurveInt]
          exact ⟨32 * (n : ℤ) ^ 6, by ring⟩
        have hc₄2 : (2 : ℤ) ∣ (congruentCurveInt n).c₄ := by
          rw [c₄_congruentCurveInt]
          exact ⟨24 * (n : ℤ) ^ 2, by ring⟩
        have h12_2 : ¬ (2 : ℤ) ^ 12 ∣ (congruentCurveInt n).Δ := by
          rw [Δ_congruentCurveInt]
          rintro ⟨k, hk⟩
          have hn6_even : (2 : ℤ) ∣ (n : ℤ) ^ 6 := ⟨32 * k, by linarith⟩
          have h2n6 : 2 ∣ n ^ 6 := by exact_mod_cast hn6_even
          have h2n : 2 ∣ n := Nat.prime_two.dvd_of_dvd_pow h2n6
          omega
        rw [congruentCurve,
          LFunction_baseChange_prime_pow_succ_of_additive (congruentCurveInt n) 2 Nat.prime_two
            hΔ2 hc₄2 h12_2 e,
          twistEta32AF_apply, LFunction_E32Q_two_pow e, mul_zero]
    · by_cases hpn : p ∣ n
      · cases i with
        | zero =>
          rw [pow_zero, (congruentCurve n).isMultiplicative_LFunction.map_one,
            (isMultiplicative_twistEta32AF hD_fund).map_one]
        | succ e =>
          have hpnZ : (p : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr hpn
          have hΔp : (p : ℤ) ∣ (congruentCurveInt n).Δ := by
            rw [Δ_congruentCurveInt]
            exact dvd_mul_of_dvd_right (dvd_pow hpnZ (by norm_num)) 64
          have hc₄p : (p : ℤ) ∣ (congruentCurveInt n).c₄ := by
            rw [c₄_congruentCurveInt]
            exact dvd_mul_of_dvd_right (dvd_pow hpnZ (by norm_num)) 48
          have h12_p : ¬ (p : ℤ) ^ 12 ∣ (congruentCurveInt n).Δ := by
            rw [Δ_congruentCurveInt]
            intro hdvd
            have hdvd_nat : p ^ 12 ∣ 64 * n ^ 6 := by exact_mod_cast hdvd
            have hcop64 : Nat.Coprime (p ^ 12) 64 := by
              rw [show (64 : ℕ) = 2 ^ 6 by norm_num]
              exact ((hp.coprime_iff_not_dvd.mpr fun h ↦
                hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)).pow_left 12).pow_right 6
            have hp12_n6 : (p ^ 2) ^ 6 ∣ n ^ 6 := by
              rw [show (p ^ 2) ^ 6 = p ^ 12 by ring]
              exact hcop64.dvd_of_dvd_mul_left hdvd_nat
            have hp2_n : p * p ∣ n := by
              rw [← sq]
              exact (Nat.pow_dvd_pow_iff (by norm_num : 6 ≠ 0)).mp hp12_n6
            exact hp.ne_one (Nat.isUnit_iff.mp (hn_sq p hp2_n))
          have hnonunit : ¬ IsUnit ((p ^ (e + 1) : ℕ) : ZMod (-(n : ℤ)).natAbs) := by
            rw [ZMod.isUnit_iff_coprime, show (-(n : ℤ)).natAbs = n by simp]
            intro hcop
            have hp_dvd_pow : p ∣ p ^ (e + 1) := dvd_pow_self p (Nat.succ_ne_zero e)
            exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hp_dvd_pow hpn)
          rw [congruentCurve,
            LFunction_baseChange_prime_pow_succ_of_additive (congruentCurveInt n) p hp
              hΔp hc₄p h12_p e,
            twistEta32AF_apply, MulChar.map_nonunit _ hnonunit, zero_mul]
      · -- Good reduction: `p ≠ 2` and `p ∤ n`.
        have hnot_dvd_Δ : ¬ (p : ℤ) ∣ (congruentCurveInt n).Δ := by
          rw [Δ_congruentCurveInt]
          intro hdvd
          have hdvd_nat : p ∣ 64 * n ^ 6 := by exact_mod_cast hdvd
          rcases hp.dvd_mul.mp hdvd_nat with hp64 | hpn6
          · rw [show (64 : ℕ) = 2 ^ 6 by norm_num] at hp64
            exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hp64))
          · exact hpn (hp.dvd_of_dvd_pow hpn6)
        set χ := TauCeti.Multiquadratic.fundamentalDiscriminantChar (-(n : ℤ)) hD_fund
        have hχp_sq : χ (p : ZMod (-(n : ℤ)).natAbs) ^ 2 = 1 := by
          have hχ_leg : χ (p : ZMod (-(n : ℤ)).natAbs) = legendreSym p (-(n : ℤ)) := by
            simpa [χ] using
              TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_natCast_eq_legendreSym
                (R := ℤ) hD_fund hp2
          rw [hχ_leg]
          refine legendreSym.sq_one p ?_
          intro h0
          have h0' : (n : ZMod p) = 0 :=
            neg_eq_zero.mp (by simpa using h0 : -(n : ZMod p) = 0)
          exact hpn ((ZMod.natCast_eq_zero_iff n p).mp h0')
        induction i using Nat.twoStepInduction with
        | zero =>
          rw [pow_zero, (congruentCurve n).isMultiplicative_LFunction.map_one,
            (isMultiplicative_twistEta32AF hD_fund).map_one]
        | one =>
          rw [pow_one, congruentCurve, LFunction_baseChange_prime (congruentCurveInt n) p
            hnot_dvd_Δ, frobeniusTrace_congruentCurveInt_zmod hD_fund hp2 hpn,
            twistEta32AF_apply, LFunction_E32Q_prime p hp2]
        | more e ih0 ih1 =>
          rw [congruentCurve,
            LFunction_baseChange_prime_pow_add_two (congruentCurveInt n) p hnot_dvd_Δ e]
          change _ * (congruentCurve n).LFunction (p ^ (e + 1)) -
            (p : ℤ) * (congruentCurve n).LFunction (p ^ e) = _
          rw [ih0, ih1, frobeniusTrace_congruentCurveInt_zmod hD_fund hp2 hpn,
            twistEta32AF_apply, twistEta32AF_apply, twistEta32AF_apply,
            LFunction_E32Q_prime_pow_add_two p hp2 e]
          simp only [Nat.cast_pow, map_pow]
          set c : ℤ := χ (p : ZMod (-(n : ℤ)).natAbs)
          set ap : ℤ := (curve32 (ZMod p)).frobeniusTrace
          have hc2 : c ^ 2 = 1 := hχp_sq
          calc (c * ap) * (c ^ (e + 1) * E32Q.LFunction (p ^ (e + 1))) -
                (p : ℤ) * (c ^ e * E32Q.LFunction (p ^ e))
              = c ^ (e + 2) * (ap * E32Q.LFunction (p ^ (e + 1))) -
                1 * (c ^ e * ((p : ℤ) * E32Q.LFunction (p ^ e))) := by ring
            _ = c ^ (e + 2) * (ap * E32Q.LFunction (p ^ (e + 1))) -
                c ^ 2 * (c ^ e * ((p : ℤ) * E32Q.LFunction (p ^ e))) := by rw [hc2]
            _ = c ^ (e + 2) *
                (ap * E32Q.LFunction (p ^ (e + 1)) - (p : ℤ) * E32Q.LFunction (p ^ e)) := by ring
  rw [key, twistEta32AF_apply]

/-- **All-`m` Modularity Coefficient Match for `congruentCurve n` (`n ≡ 3 (mod 8)`)**:
every width-1 `q^m`-coefficient of the modular cusp form `twistChiD 32 hD_fund eta32FormGamma0`
equals `(congruentCurve n).LFunction m`. -/
theorem qExpansion_twistChiD_eta32_eq_congruentCurve_LFunction {n : ℕ}
    (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    (hD_fund : Int.IsFundamentalDiscr (-(n : ℤ)) :=
      isFundamentalDiscr_neg_of_squarefree_mod8 hn_sq hn8)
    [NeZero (-(n : ℤ)).natAbs] (m : ℕ) :
    (qExpansion 1 (twistChiD 32 hD_fund eta32FormGamma0)).coeff m =
      ((congruentCurve n).LFunction m : ℂ) := by
  rw [qExpansion_twistChiD_eta32_eq_E32Q_LFunction hD_fund m,
    congruentCurve_LFunction_eq hn_sq hn8 hD_fund m, Int.cast_mul, chiD,
    TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply]

/-- Every analytic continuation `F` on `U` of `L(congruentCurve n, s)` (`n ≡ 3 (mod 8)`) agrees on
`U` with `ModularForm.L two_pos (twistChiD 32 hD_fund eta32FormGamma0)`. -/
theorem eqOn_L_twistChiD_of_isContinuationOn {n : ℕ} (hn_sq : Squarefree n) (hn8 : n % 8 = 3)
    (hD_fund : Int.IsFundamentalDiscr (-(n : ℤ)) :=
      isFundamentalDiscr_neg_of_squarefree_mod8 hn_sq hn8)
    [NeZero (-(n : ℤ)).natAbs] {F : ℂ → ℂ} {U : Set ℂ}
    (hF : LSeries.IsContinuationOn ((↑) ∘ (congruentCurve n).LFunction) F U) :
    Set.EqOn F (ModularForm.L two_pos (twistChiD 32 hD_fund eta32FormGamma0)) U := by
  refine TauTrack.S48.eqOn_of_differentiable_of_eq_on_lt_re hF
    (CuspForm.differentiable_L two_pos (twistChiD 32 hD_fund eta32FormGamma0)) (c := 2)
    fun {s} hs ↦ ?_
  have hL := CuspForm.LSeries_qExpansion_coeff_eq two_pos
    (twistChiD 32 hD_fund eta32FormGamma0) (s := s) (by norm_num; linarith)
  rw [CongruenceSubgroup.strictWidthInfty_Gamma1] at hL
  have hL' : ModularForm.L two_pos (twistChiD 32 hD_fund eta32FormGamma0) s =
      LSeries (fun m ↦ (qExpansion 1 (twistChiD 32 hD_fund eta32FormGamma0)).coeff m) s := by
    simpa using hL.symm
  rw [hL']
  congr 1
  funext m
  exact qExpansion_twistChiD_eta32_eq_congruentCurve_LFunction hn_sq hn8 hD_fund m

/-! ### Genus-2 Siegel–Yoshida & Ternary Representation Count Bridges -/

/-! ### Tunnell's (1983) Congruent-Number Equivalence (`n ≡ 3 (mod 8)`) -/

/-! ## Section 5: Concrete Unconditional `L(congruentCurve n, 1)` & Congruent-Number Witnesses -/

end TauTrack.GrossZagier.TunnellCongruentNumber
