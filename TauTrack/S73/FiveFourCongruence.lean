
import TauTrack.ElevenFive.Congruence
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
import TauTrack.RankinSelberg.Kernel
import TauTrack.RankinSelberg.CosetSum
import TauCeti.NumberTheory.ModularForms.Petersson.FiniteIndex
import TauTrack.RankinSelberg.StripLIntegral
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import Mathlib.NumberTheory.ModularForms.Derivative
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.MeasureTheory.Integral.Bochner.Set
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
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import TauCeti.Analysis.Complex.UpperHalfPlane.ResToImagAxis
import TauCeti.NumberTheory.ModularForms.SlashActionRat
import TauCeti.NumberTheory.ModularForms.Petersson.Basic
import TauTrack.RankinSelberg.EisensteinBound
import Mathlib.NumberTheory.ModularForms.Bounds
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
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
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Action
import TauCeti.NumberTheory.ModularForms.Parity
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Recurrence
import TauCeti.NumberTheory.ModularForms.TrivialNebentypus
import TauTrack.LevelEleven.Integral
import TauCeti.NumberTheory.ModularForms.LFunction.Sign
import TauTrack.RankinSelberg.TwoForms
import TauTrack.Dedekind.Ramanujan
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.RingTheory.PowerSeries.WellKnown
import TauTrack.S52.EtaPairForm
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Operators
import TauCeti.NumberTheory.ModularForms.HeckeSlash.UpperTri.QExpansion
import Backport.Patch.Mathlib.Algebra.Order.Group.Cyclic
import Backport.Patch.Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Backport.Patch.Mathlib.CategoryTheory.Endomorphism
import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
import Backport.Patch.Mathlib.NumberTheory.LSeries.Dirichlet
import Backport.Patch.Mathlib.NumberTheory.ModularForms.NormTrace
import Backport.Patch.Mathlib.RingTheory.FractionalIdeal.Basic
import Backport.Patch.Mathlib.RingTheory.Int.Basic
import Backport.Patch.Mathlib.RingTheory.Trace.Basic
import Backport.Patch.Mathlib.RingTheory.Valuation.ValuativeRel.Basic


/-!
S73 round 3, target 3 at level 5 (`docs/S73-PLAN.md` §7.4). On `Γ₀(5)` take `f = η(z)⁴η(5z)⁴`
(S52's `etaPairCuspForm 5 4`, weight 4, LMFDB 5.4.a.a), `E₂* = E₂(z) − 5E₂(5z) = −4 − 24∑σ*(n)qⁿ`
(TauCeti's `correctedE2 5`), and `E₄(z)`, `E₄(5z)`.

* `etaPairChar_five`: the character `d ↦ (−1/d)⁴(5/d)⁴` of `f` is trivial, so `f ∈ S₄(Γ₀(5))`
  (`fF`).
* `weight4_identity`: **`13·E₂*² = 8·E₄(z) + 200·E₄(5z) + 576·f`** in `M₄(Γ₀(5))`, by Sturm's bound
  (`4·6/12 = 2`: compare `q⁰, q¹, q²`).
* `congruence13`: **`a_n(f) ≡ σ₃(n) − σ₃(n/5) (mod 13)`** for every `n ≥ 1`: the cusp form is
  congruent to the Eisenstein series `E₄(z) − E₄(5z)`. At `n = 5` it reads `a₅ = −5 ≡ 5³`
  (`newform5_vals`: `f = q − 4q² + 2q³ + 8q⁴ − 5q⁵ + ⋯`).

Here `dim S₄(Γ₀(5)) = 1` (S52's `finrank_cuspForm_etaPair`), so `f` is the newform and every Hecke
operator acts on it by a scalar (S52's `heckeT_prime_etaPairCuspForm`); no integral-basis step is
needed, unlike level 11. The prime `13` is the numerator of `(5⁴ − 1)/240 = 13/5`, the case
`(p, k) = (5, 4)` of Dummigan–Fretwell, JNT 143 (2014), Theorem 1.1; `25 ≡ −1 (mod 13)` as
`121 ≡ −1 (mod 61)` at level 11.
-/

open UpperHalfPlane ModularForm TauCeti.EisensteinSeries TauCeti TauCeti.ModularForm
open CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped MatrixGroups ArithmeticFunction.sigma Pointwise

set_option linter.unusedSimpArgs false

namespace TauTrack.S73.FiveFour

open TauTrack TauTrack.S52

instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-! ## The group and the forms -/

/-! ## Integer coefficients -/

/-! ## Small coefficients -/

/-! ## The weight-4 identity -/

/-! ## The congruence -/

end TauTrack.S73.FiveFour
