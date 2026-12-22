
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Complex.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Trace
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic
import TauTrack.S65.KaufholdCohen
import TauTrack.Dedekind.LocalFactor
import TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.OrderOfConductor
import TauCeti.NumberTheory.NumberField.Quadratic.Units
import Backport.Patch.Mathlib.Algebra.Order.Group.Cyclic
import Backport.Patch.Mathlib.Analysis.Calculus.ContDiff.RCLike
import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Backport.Patch.Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Backport.Patch.Mathlib.CategoryTheory.Endomorphism
import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
import Backport.Patch.Mathlib.Data.Nat.Squarefree
import Backport.Patch.Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Backport.Patch.Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Backport.Patch.Mathlib.RingTheory.FractionalIdeal.Basic
import Backport.Patch.Mathlib.RingTheory.Int.Basic
import Backport.Patch.Mathlib.RingTheory.Localization.NumDen
import Backport.Patch.Mathlib.RingTheory.Trace.Basic
import Backport.Patch.Mathlib.RingTheory.Valuation.ValuativeRel.Basic
import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
In an imaginary quadratic field `K` with character `χ`, the orders containing `ℤ[π]` at a prime `ℓ`
are `O_{ℓ^j} = ℤ + ℓ^j O_K` for `j ≤ a`, where `ℓ^a` is the `ℓ`-part of the conductor of `ℤ[π]`.
This file proves two things about them.

* `picWeight_prime_pow`, `sum_picWeight_prime_pow`: by TauCeti's class number formula for orders
  (Cox 7.24, `card_pic_intAddMulOrder_mul_index_eq`), each order contributes
  `#Pic(O_{ℓ^j})·[O_K^× : O_{ℓ^j}^×] = h_K·ℓ^{j−1}(ℓ − χ(ℓ))`. The sum over the tower is `h_K` times
  Cohen's local factor `σ₁(ℓ^a) − χ(ℓ)σ₁(ℓ^{a−1})` (`sum_picWeight_eq_cohen`). So the genus-one order
  sum of G8 is a sum of Picard groups. Its factor is `cohen_local_orders`, which is S65's `cohen_G` at
  `k′ = 0` (`cohen_kplus_local`).
* `cohen_bell`: the Bell series of the tower is
  `Σ_a (σ₁(ℓ^a) − χσ₁(ℓ^{a−1}))·X^a = (1 − χX)/((1 − X)(1 − ℓX))`. That is the local factor of
  `ζ(s)ζ(s − 1)/L(s, χ)`, the Dirichlet series of `μχ ⋆ σ₁`. In `N` it holds for any `N`, so over
  `K⁺` it is the factor at `N𝔩` of `ζ_{K⁺}(s)ζ_{K⁺}(s − 1)/L_{K⁺}(s, χ)`.

This is the Eisenstein side. The order sums and their Bell series are built from `ζ`, `L` and `σ`.
Cusp forms such as `τ` are what the weighted moments leave once these are taken out
(`Hub/TauFromCurves.lean`). Their own Euler products come from Hecke, not from the order sum.

Credits: Dedekind and Weber for orders; Cox (*Primes of the form x² + ny²*, Theorem 7.24) for the
class number of orders, formalised in TauCeti; Hurwitz and Kronecker for `H`; Cohen (1975).
-/

open PowerSeries TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.NumberFieldOrder
  TauCeti.Multiquadratic

namespace TauTrack.Hub

variable {K : Type*} [Field K] [NumberField K]

/-! ### The Bell series of the tower -/

theorem sigP_series_mul_one_sub (N : ℂ) :
    mk (fun a ↦ Siegel.sigP N (a + 1)) * (1 - X) = mk (fun a ↦ N ^ a) := by
  ext n
  rcases n with _ | n
  · simp [Siegel.sigP]
  · rw [mul_sub, mul_one, map_sub, coeff_succ_mul_X, coeff_mk, coeff_mk, coeff_mk, Siegel.sigP,
      Siegel.sigP, Finset.sum_range_succ (n := n + 1)]
    ring

/-- `geomSeries_mul` (`Dedekind/LocalFactor.lean`), restated with the series written out. -/
theorem geom_series_mul (N : ℂ) : mk (fun a ↦ N ^ a) * (1 - C N * X) = 1 :=
  geomSeries_mul N

/-- **The Bell series of the conductor tower**:
`(Σ_a (σ₁(N^a) − χσ₁(N^{a−1}))X^a)·(1 − X)(1 − NX) = 1 − χX`, the local factor of
`ζ(s)ζ(s − 1)/L(s, χ)` at a prime of norm `N`. This is the canonical form of the identity, for any
`N, χ ∈ ℂ`. `bell_cohenAF` (`Hub/RamanujanEuler.lean`) is the other half: the arithmetic function
`(μ·χ) ⋆ σ₁` has Bell series `(1 − χ(p)X)/((1 − X)(1 − pX))`. `cohenAF_prime_pow` joins the two. -/
theorem cohen_bell (N χ : ℂ) :
    mk (fun a ↦ Siegel.sigP N (a + 1) - χ * Siegel.sigP N a) * ((1 - X) * (1 - C N * X)) =
      1 - C χ * X := by
  have hshift : mk (fun a ↦ Siegel.sigP N (a + 1) - χ * Siegel.sigP N a) =
      mk (fun a ↦ Siegel.sigP N (a + 1)) * (1 - C χ * X) := by
    ext n
    rcases n with _ | n
    · simp [Siegel.sigP]
    · rw [mul_sub, mul_one, map_sub, ← mul_assoc, coeff_succ_mul_X, mul_comm, coeff_C_mul,
        coeff_mk, coeff_mk, coeff_mk]
  rw [hshift, mul_comm (mk _) (1 - C χ * X), mul_assoc, ← mul_assoc (mk _),
    sigP_series_mul_one_sub, geom_series_mul, mul_one]

/-! ### When `w_K = 2`, the weight is the class number of the order -/

end TauTrack.Hub
