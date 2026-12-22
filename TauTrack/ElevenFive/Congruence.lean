module

public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Level
public import TauCeti.LinearAlgebra.IntegralLattice.Signature
public import TauCeti.LinearAlgebra.IntegralLattice.Even
public import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.ModularForms.Identities
public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
public import TauCeti.NumberTheory.ModularForms.Degeneracy
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteProd
public import TauCeti.NumberTheory.ModularForms.SturmBound
public import TauCeti.NumberTheory.ModularForms.Norm.Trace
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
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
public import TauCeti.NumberTheory.ModularForms.SlashActionRat
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Action
public import TauCeti.NumberTheory.ModularForms.Parity
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Recurrence
public import TauCeti.NumberTheory.ModularForms.TrivialNebentypus
public import TauTrack.LevelEleven.Integral
public import TauCeti.Algebra.Module.ZLattice.SignedDiscriminant
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.GeneralLevel
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.RealModel
public import TauCeti.NumberTheory.ModularForms.Cusps.ConstantTerm
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Basic
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Character
import Mathlib.Tactic
public import Backport.Patch.Mathlib.Algebra.Order.Group.Cyclic
public import Backport.Patch.Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Endomorphism
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Backport.Patch.Mathlib.NumberTheory.LSeries.Dirichlet
public import Backport.Patch.Mathlib.NumberTheory.ModularForms.QExpansion
public import Backport.Patch.Mathlib.RingTheory.FractionalIdeal.Basic
public import Backport.Patch.Mathlib.RingTheory.Int.Basic
public import Backport.Patch.Mathlib.RingTheory.Trace.Basic
public import Backport.Patch.Mathlib.RingTheory.Valuation.ValuativeRel.Basic


/-!
For `f = q ∏ (1 − qⁿ)² (1 − q¹¹ⁿ)² = ∑ a(n) qⁿ` (`newform11`, LMFDB 11.2.a.a, the modular form
of the elliptic curve 11a1),

**`a(n) ≡ σ*(n) (mod 5)`** for every `n ≥ 1`,   `σ*(n) = σ(n) − 11 σ(n/11) = ∑_{d ∣ n, 11 ∤ d} d`

(`newform11_modEq_sigmaStar`), and in particular **`a(p) ≡ 1 + p (mod 5)`** for every prime
`p ≠ 11` (`newform11_prime_modEq`). This is the level-11, weight-2 analogue of Ramanujan's
`τ(n) ≡ σ₁₁(n) (mod 691)`: `5` is the numerator of `(11 − 1)/12`.

The same argument as for 691 (`Workshop/RamanujanCongruences`). The Eisenstein series
`E = E₂(z) − 11 E₂(11z) = −10 − 24 ∑ σ*(n) qⁿ` (TauCeti's `correctedE2 11`) has the prime 5 in
the denominator of its normalisation `Ẽ = E/(−10) = 1 + (12/5) ∑ σ*(n) qⁿ`. The theta series
`θ` of the lattice `(2 1; 1 6) ⊕ (2 1; 1 6)` (`theta11`) is a form on `Γ₀(11)` with integer
coefficients `r(n)` and constant term `1`. At prime level, subtracting the Eisenstein multiple
with the same constant term leaves a cusp form (TauCeti's
`sub_smul_correctedE2_mem_cuspFormSubmodule_iff`), and the cusp forms are the multiples of `f`
(`cuspForm_eq_coeff_one_smul`):

`θ = Ẽ + c f`,   so   `5 r(n) = 12 σ*(n) + (5 r(1) − 12) a(n)`,

and modulo 5: `12 σ*(n) ≡ 12 a(n)`. (Numerically `r(1) = 4` and `5θ = 5Ẽ + 8f`,
`scripts/numerics/theta11_mod5.py`; the value of `r(1)` is not needed.)

Part of S35(a) in `docs/ROADMAP.md`.
-/

@[expose] public section

open UpperHalfPlane ModularForm TauCeti.EisensteinSeries
open scoped MatrixGroups ArithmeticFunction.sigma

namespace TauTrack.ElevenFive

instance fact_prime_eleven : Fact (Nat.Prime 11) := ⟨by norm_num⟩

/-! ## The divisor sum and the primes -/

end TauTrack.ElevenFive
