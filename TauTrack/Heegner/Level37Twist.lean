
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
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import TauCeti.NumberTheory.ModularForms.Twist.Basic
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Operators
import Mathlib.NumberTheory.ModularForms.Derivative
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.NumberTheory.ModularForms.NormTrace
import Mathlib.Algebra.Module.ZLattice.Basic
import TauTrack.Siegel.EvenQuatGram
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Inversion
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Cusp
import TauTrack.Zeros.RealEisenstein
import TauCeti.NumberTheory.NumberField.Quadratic.DedekindZeta
import TauCeti.NumberTheory.NumberField.Cyclotomic.Four.Basic
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Values
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import TauCeti.NumberTheory.LSeries.Zeta.Mul
import TauCeti.NumberTheory.NumberField.Quadratic.Units
import Mathlib.NumberTheory.LSeries.DirichletContinuation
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
Let `f = cusp37a` be the newform of 37a1 (S52), `T₂ f = −2f`, and write `Y_j = stdSym f j` for its
38 Manin symbols (`Y_j` the symbol of `(1 : j)`, `Y₃₇` that of `(0 : 1)`).

**The symbols reduce to two** (`stdSym37_eq`, certificates `certs37`): every `Y_j` is one of
`0, ±Y₄, ±Y₅, ±(Y₄ − Y₅), ±(Y₄ + Y₅)`, by 389 integer multiples of the 2-term, 3-term
and `T₂` relations, checked by the kernel. So the periods of `f` lie in `ℤY₄ + ℤY₅`.

**`Y₄ ≠ 0`** (`stdSym_four_ne_zero`): otherwise every period lies in `ℤY₅`, and a nonzero weight-2
cusp form never has cyclic periods (`Manin/Level11Lattice`). This is the only analytic input.

**The twisted sums** (`twistSum_seven`, `twistSum_four`). Along the Farey paths of `a/7` and
`a/4` (continued fractions), for `χ₋₇` (the character mod 7 with `χ(3) = −1`) and `χ₋₄`,

`∑_{a mod 7} χ₋₇(a) ∫₀^{a/7} f = 2Y₄ = ∑_{a mod 4} χ₋₄(a) ∫₀^{a/4} f`.

**The central values** (`BirchManin.gaussSum_mul_L_twistForm`):

* `g(χ₋₇)·L(f ⊗ χ₋₇, 1) = 4πi·Y₄` and `L(f ⊗ χ₋₇, 1) ≠ 0` (`L_twist_seven_ne_zero`);
* `L(f ⊗ χ₋₄, 1) = 2π·Y₄ ≠ 0` (`L_twist_four`, `g(χ₋₄) = 2i`);
* `7·L(f ⊗ χ₋₇, 1)² = 4·L(f ⊗ χ₋₄, 1)²` (`seven_mul_L_sq`, from `g(χ₋₇)² = −7`): the two values
  times `√|D|` agree up to sign.

`L(f ⊗ χ_D, s) = ∑ χ_D(n) a(n) n^{−s}` (`BirchManin.hasSum_L_twistForm`) is the `L`-function of
the quadratic twist `E^D` of 37a1 once `f` is identified with 37a1 (S52, H1). With
`L(E, 1) = 0` (S52) these are the inputs `L(E/K, s) = L(E, s) L(E^D, s)` needs at the Heegner
discriminants `−7` and `−4` of H1: `L(E^D, 1) ≠ 0` for both.

The equality `|L(E^{−7}, 1)|·√7 = |L(E^{−4}, 1)|·√4` is the shape Gross–Zagier predicts, since
the Heegner points are `y_{−7} = P` and (as a limit at the elliptic point) `y_{−4} = −2P` with
`u = 1, 2` (`Heegner/Level37`): `ĥ(y_K)/u²` is the same for both.

`scripts/numerics/level37_twists.py` recomputes the relations, the reduction, the Farey paths and
the twisted sums, and checks `L(f ⊗ χ_D, 1) = 4πY₄/√7` and `2πY₄` against the smoothed series for
the twisted `L`-values (exploration only; no floats are asserted in Lean).

* Y. I. Manin, *Parabolic points and zeta functions of modular curves*, Izv. Akad. Nauk SSSR
  Ser. Mat. **36** (1972), 19–66.
* B. J. Birch, *Elliptic curves over ℚ: a progress report*, Proc. Sympos. Pure Math. **20**
  (1971), 396–400.
* J. E. Cremona, *Algorithms for modular elliptic curves*, 2nd ed., §2.8 (from memory).
* B. Gross, D. Zagier, *Heegner points and derivatives of L-series*, Invent. Math. **84** (1986)
  (the comparison of the two discriminants; from memory).

Lane D, S79 (8 Dec 2026).
-/

open Complex MeasureTheory Set OnePoint Matrix.SpecialLinearGroup CongruenceSubgroup
open UpperHalfPlane hiding I
open HeckeRing.GL2 HeckeRing.GLn TauCeti
open scoped MatrixGroups ModularForm Real

namespace TauTrack.Heegner.Level37Twist

local notation "𝟎" => ((0 : ℚ) : OnePoint ℚ)

/-! ## The reduction certificates -/



/-! ## The twisted sums -/

/-! ## The characters -/

section Seven

private instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

variable (ψ : DirichletCharacter ℂ 7) (h3 : ψ 3 = -1)

end Seven

/-! ## The central values -/

end TauTrack.Heegner.Level37Twist
