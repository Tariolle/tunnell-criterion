module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic
public import Backport.Patch.Mathlib.Data.Nat.Squarefree
public import Backport.Patch.Mathlib.FieldTheory.IntermediateField.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Backport.Patch.Mathlib.RingTheory.PowerSeries.Order
public import Backport.Patch.Mathlib.Topology.UniformSpace.Equiv


/-!
A sequence `(a_n)_{n ≥ 1}` can be read as a `q`-series `∑ a_n qⁿ` or as an arithmetic function.
This gives two products on the same additive group:

* **the Cauchy algebra** `R⟦q⟧`: the product of `q`-series, `(f ⋆ g)(n) = ∑_{i + j = n} f(i) g(j)`;
* **the Dirichlet algebra** `ArithmeticFunction R`: the product of arithmetic functions,
  `(f * g)(n) = ∑_{d e = n} f(d) g(e)`.

They are related by an action. The substitution `V_d : F(q) ↦ F(q^d)` is an endomorphism of
the Cauchy algebra, and `V_d V_e = V_{de}`. For an arithmetic function `g` put

  `g • F = ∑_d g(d) · V_d F`   (`dirichletAct g F`).

Then `g • (q-series of f) = q-series of (g * f)`. So the `q`-series without constant term form a
module over the Dirichlet algebra, free of rank one on the generator `q`.

The two algebras are the completed monoid algebras of `(ℕ, +)` and `(ℕ_{>0}, ×)`. By unique
factorisation the second is a product of copies of the first, one for each prime; the Bell series
realise this (`CauchyDirichlet/Bell.lean`).

* `qSeries f`: the `q`-series `∑ f(n) qⁿ` of an arithmetic function.
* `coeff_qSeries_mul`: the product of the Cauchy algebra is the Cauchy product.
* `V d`, `V_eq_expand`, `V_mul`, `V_V`: the substitution `q ↦ q^d`, an endomorphism of the
  Cauchy algebra.
* `dirichletAct_qSeries`: the Dirichlet algebra acts through the `V_d`.
* `dirichletAct_mul`, `dirichletAct_one`: the module laws.
* `qSeries_zeta`, `dirichletAct_pow_qSeries_zeta`: the Lambert series. The geometric series
  `q/(1 − q)` is the `q`-series of `ζ`, and `n^k • q/(1 − q) = ∑ σ_k(n) qⁿ`, the non-constant part
  of an Eisenstein series.
-/

@[expose] public section

open PowerSeries ArithmeticFunction Finset
open scoped ArithmeticFunction.zeta ArithmeticFunction.sigma

namespace TauTrack.CauchyDirichlet

variable {R : Type*} [CommRing R]

/-! ## The `q`-series of an arithmetic function -/

/-! ## The substitutions `q ↦ q^d` -/

/-! ## The Dirichlet algebra acts on `q`-series: the `q`-expansion module -/

/-! ## Lambert series and Eisenstein series -/

/-! ## The Euler derivation `θ = q · d/dq` -/

/-- Euler derivation `θ f = q · f'` on `R⟦X⟧`. -/
noncomputable def thetaD (f : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n => (n : R) * coeff n f

@[simp] theorem coeff_thetaD (n : ℕ) (f : R⟦X⟧) :
    coeff n (thetaD f) = (n : R) * coeff n f := coeff_mk _ _

@[simp] theorem thetaD_one : thetaD (1 : R⟦X⟧) = 0 := by
  ext n
  cases n <;> simp

@[simp] theorem thetaD_X : thetaD (X : R⟦X⟧) = X := by
  ext n
  rcases eq_or_ne n 1 with rfl | hn
  · simp
  · simp [coeff_X, hn]

theorem thetaD_mul (f g : R⟦X⟧) : thetaD (f * g) = thetaD f * g + f * thetaD g := by
  ext n
  rw [coeff_thetaD, map_add, coeff_mul, coeff_mul, coeff_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  have hp' := mem_antidiagonal.mp hp
  rw [coeff_thetaD, coeff_thetaD, ← hp']
  push_cast
  ring

end TauTrack.CauchyDirichlet
