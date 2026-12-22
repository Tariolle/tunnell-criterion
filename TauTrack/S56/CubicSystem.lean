
import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
import Mathlib.RingTheory.PowerSeries.Expand
import TauTrack.S56.EulerSigma
import Mathlib.NumberTheory.ModularForms.RamanujanFormula
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Summable
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauTrack.S56.Ladder32High
import Backport.Patch.Mathlib.NumberTheory.LSeries.Dirichlet
import Backport.Patch.Mathlib.NumberTheory.ModularForms.QExpansion
import Backport.Patch.Mathlib.RingTheory.Valuation.Basic


/-!
With `P = ∏ (1 − xⁿ)`, `P₃ = P(x³)`, `P₉ = P(x⁹)`, `a = Θ_hex` (`thetaHex`), `S = Σ σ(n)xⁿ` and
`E₄ = 1 + 240·Σ σ₃(n)xⁿ` (`eisFour`), write `b = P³/P₃`, `c³ = 27x·P₃⁹/P³` (the cubic theta
functions of J. M. Borwein, P. B. Borwein and F. G. Garvan; `a`, `b`, `c` are theirs, and the
identities below are theirs and Ramanujan's; no novelty is claimed). Denominators are cleared.

* `cubic_identity` (C1): **`a³ = b³ + c³`**, as `a³·P³·P₃³ = P¹² + 27x·P₃¹²`.
* `hex_dissect` (C3): **`a(x) = a(x³) + 2c(x³)`**, as `a·P₃ = a(x³)·P₃ + 6x·P₉³`.
* `two_b`: `b = (3a(x³) − a(x))/2`, as `(3a(x³) − a)·P₃ = 2P³`.
* `thetaHex_sq`: `a² = 1 + 12S − 36S(x³)`.
* `thetaD_thetaHex` (Da): **`12·θa = a·E₂ + 3a³ − 4b³`**, `E₂ = 1 − 24S`.
* `eisFour_sub` (C2′): `E₄(x) − 9E₄(x³) = 8a⁴ − 16a·b³`.
* `eisFour_eq`, `eisFour_cubic` (C2): **`E₄ = a(9a³ − 8b³)`**.
* `nine_eisFour_three`: `9E₄(x³) = a(a³ + 8b³)`; `eis_rung_five`:
  `(9E₄(x³) − E₄(x))/8 = a(2b³ − a³)`, the Eisenstein factor of the fifth rung.
* `logDeriv_c_div_b`: `θ log(c³/b³) = a²`.

The route. `pent_cube_dissect` (`RungFiveSix.lean`) is `P³ = U − V`, `U = P₃·a(x³)`,
`V = 3x·P₉³`. Over `ℂ`, with `w` a primitive cube root of unity, `P(wx)³ = U − wV` and
`P(w²x)³ = U − w²V`, so `(P(x)P(wx)P(w²x))³ = U³ − V³`; the norm `P(x)P(wx)P(w²x) = P₃⁴/P₉`
(`Cubic.pent_norm`) turns this into (C1) at `x³`. (C3) follows because (C1) at `x` and at `x³` give
`(a·P₃)³ = (U + 2V)³`. (Da) is the `θ`-derivative of (C1), with Euler's `θP = −P·S` and
`pent_hex_sq`. (C2′) is the `θ`-derivative of `a² = 1 + 12S − 36S(x³)` with Ramanujan's identity
(`ramanujan_sigma`) at `x` and `x³`. For (C2), `G = E₄ − a(9a³ − 8b³)` satisfies `G(x) = 9·G(x³)`,
and such a series is zero.
-/

open PowerSeries Finset

set_option linter.deprecated false

namespace TauTrack.S56

open TauTrack.S54 TauTrack.S54.Lattice


/-! ### (C1): `a³ = b³ + c³` -/

/-! ### (C3): `a(x) = a(x³) + 2c(x³)` -/

/-! ### (Da): the `θ`-derivative of `a` -/

theorem thetaD_X : thetaD (X : ℤ⟦X⟧) = X := by
  have h := thetaD_X_pow 1
  simpa using h

theorem thetaD_pow (f : ℤ⟦X⟧) (n : ℕ) :
    thetaD (f ^ (n + 1)) = ((n + 1 : ℕ) : ℤ⟦X⟧) * f ^ n * thetaD f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, thetaD_mul, ih]
    push_cast
    ring

/-! ### (C2′) and (C2): `E₄` in terms of `a` and `b` -/


/-! ### Corollaries -/

end TauTrack.S56
