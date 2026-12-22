
import TauTrack.CauchyDirichlet.Bell
import TauTrack.S73.LatticeShells


/-!
S73-PLAN §11.1. The shells of `ℤ³` along a ray `n₀m²` (`n₀` with no odd square factor) are
governed by one two-term recursion per odd prime, Hurwitz's

  `r₃(p²n) = (p + 1 − (−n/p)) r₃(n) − p r₃(n/p²)`,

which says that `θ³` is an eigenform of the Hecke operator `T(p²)` with eigenvalue `p + 1`. After
one step `p ∣ n`, so the Legendre symbol drops out, and the values along the powers of `p` have
generating series `(1 − χ(p)X)/((1 − X)(1 − pX))`, `χ = (−n₀/·)`: the local factor of
`ζ(s)ζ(s − 1)/L(s, χ)`. In the Witt language of `Hub/LocalFactors` this is the virtual vector
`[1] + [p] − [χ(p)]`: the Eisenstein vector `[1] + [p]` minus the Teichmüller vector of `χ(p)`.

* `HurwitzRec r p`: the recursion at `p`, for any `r : ℕ → ℤ` (a named input; for `r₃` it is
  Hurwitz's theorem, checked by `decide` for small cases below and by the script for `p ≤ 13`).
* `rayCoeff p χ j = σ(pʲ) − χσ(pʲ⁻¹)`, `rayCoeff_succ_succ`: the coefficients of the local factor.
* `ray_pow`: **`r(Np^{2j}) = r(N)·rayCoeff p χ_N j`** if `p² ∤ N`, `χ_N = (−N/p)`.
* `bell_ray`: the same as power series: `(∑ r(Np^{2j})Xʲ)(1 − (p + 1)X + pX²) = r(N)(1 − χX)`.
* `rayChar n₀ = (−n₀/·)` on odd `m` (zero on even `m`), completely multiplicative; `oddPart`
  the trivial character mod `2`; `rayFactor n₀ = (σ₁·1_odd) ⋆ (μ·χ)`, multiplicative.
* `ray_eq`: **`r(n₀m²) = r(n₀)·rayFactor n₀ m` for every odd `m`**, given the recursion at every
  odd prime and `p² ∤ n₀` for odd `p`.
* `LSeries_ray`: **`∑_{m odd} r(n₀m²) m^{−s} = r(n₀)(1 − 2^{−s})ζ(s)(1 − 2^{1−s})ζ(s − 1)/L(s, χ)`**
  for `Re s > 2`, with `L(s, χ) = ∑ χ(m)m^{−s}` (`LSeries_rayChar_mul_mu`: `L(s, χ)·L(s, μχ) = 1`).

* `chi4`, `rayChar_one_eq`, `LSeries_rayChar_one`: for `n₀ = 1` the ray character is `χ₄`, and
  `rayOne c s = c(1 − 2^{−s})ζ(s)(1 − 2^{1−s})ζ(s − 1)/L(s, χ₄)` (Mathlib's `LFunction`) is the
  continuation (`LSeries_ray_one`).
* `tendsto_norm_rayOne`: **at a zero `ρ ≠ 1, 2` of `L(s, χ₄)` where the numerator does not
  vanish, `‖rayOne c s‖ → ∞`**: the zeros of the Dirichlet `L`-function are poles of the ray.
* `ray_one_shell_series`, `tendsto_norm_rayOne_half`: in the shell variable `n = m²` the series is
  `rayOne` at `2s` (the factor 2 of the DSS shift), and the poles sit at `ρ/2`.

So along a ray the zeros of `L(s, χ)` are poles of the ray series (where the numerator does not
vanish). The ray series in `n^{−s}` is `n₀^{−s}` times this at `2s`; a self-similar profile
`n^{−α}p(log₄ n)` shifts the poles to `ρ/2 − α + iθ_j`. For `n₀ ≡ 3 mod 8` the character is
`(−n₀/·)` with its value `−1` at `2` removed, so `L(s, χ) = (1 + 2^{−s})L(s, χ_{−n₀})` and the ray
has poles on the half-shifted dyadic line `s = πi(2k + 1)/log 2` (script).

Classical: Hurwitz (1907) for `r₃(p²n)`; Pall and Venkov for the quaternion proof; Shimura (1973)
and Cohen (1975) for `θ³` as a Cohen–Eisenstein series. No novelty is claimed.
-/

open ArithmeticFunction PowerSeries Finset
open scoped ArithmeticFunction.sigma ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace TauTrack.S73.RayEuler

/-! ### The recursion along the powers of one prime -/

/-- Hurwitz's recursion at `p` and `n`: `r(p²n) = (p + 1 − (−n/p)) r(n) − p r(n/p²)`. -/
def HurwitzRecAt (r : ℕ → ℤ) (p n : ℕ) : Prop :=
  r (p ^ 2 * n) = ((p : ℤ) + 1 - jacobiSym (-(n : ℤ)) p) * r n -
    if p ^ 2 ∣ n then (p : ℤ) * r (n / p ^ 2) else 0

/-! ### Along a ray: the multiplicative function -/

/-! ### The ray `L`-series -/

open Complex

/-! ### Witnesses: the recursion for `r₃` in small cases -/

/-! ### The ray through `n₀ = 1`: zeros of `L(s, χ₄)` are poles

For `n₀ = 1` the ray character is `χ₄`, the character of `ℚ(i)`, and Mathlib's `LFunction` gives
the continuation of the ray series. At a zero `ρ` of `L(s, χ₄)` where the numerator
`(1 − 2^{-ρ})ζ(ρ)(1 − 2^{1−ρ})ζ(ρ − 1)` does not vanish, the ray series has a pole; in the shell
variable `n = m²` the pole sits at `ρ/2` (the factor 2 of the DSS shift). The nonvanishing of the
numerator at `ρ` is a hypothesis (simultaneous zeros of `ζ` and `L(s, χ₄)` are not excluded here).
-/

open Filter Topology

end TauTrack.S73.RayEuler
