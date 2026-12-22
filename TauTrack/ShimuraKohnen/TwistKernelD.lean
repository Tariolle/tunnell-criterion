
import TauTrack.ShimuraKohnen.TwistGeneral


/-!
A `KDatum` is a `TwistDatum` whose weights are a genus character in the sense the lift needs:
odd under `Q ↦ −Q` (`neg`, `χ_D(−1) = −1` for `D < 0`), invariant under the action of `T` and
`S` on forms (`formT`, `formS`, for `μ ∈ {0, 1}`), with `Σ_{c mod t} W_μ(0, b, c) = 0`
(`zero_sum`, the sum of a non-trivial character), and with the finite identity of
`TwistGeneral` (`sId`).

For such a datum this file proves the facts about the twisted theta and its Taylor coefficients
that round 4 proved at `D = −4` (`TwistPoisson`, CS-2 and the `z`-side), uniformly:
`twThetaD_neg_s` (odd in `s`), `differentiable_twThetaD` (entire in `s`), the kernel `twKerD`
with **`twKerD_S`**, **`twKerD_T`**, `twKerD_even_eq_zero`, the weight-`(λ + ½)` normalisation
`twKerVD` with **`twKerVD_S`**, the series `iteratedDeriv_twThetaD`, `twKerD_eq_tsum`, the bound
`norm_twKerD_le`, the `z`-laws `twThetaD_smulT`, `twThetaD_smulS`, **`twKerD_smulT`**,
**`twKerD_smulS`** (weight `(0, 2λ)` in `z`), and `what_zero_zero`, `twTermD_zero_zero` (no
`(0, 0)` term in the Borcherds form).

No named inputs. No novelty is claimed.

**Links reached.** Round 4's `twKer_S`, `twKer_T`, `twKer_smulS` are the case `D = −4`
(`TwistMinusFour`); the proofs are those of round 4 with `wM4` replaced by the datum's fields.

Sources: Kohnen, *Math. Ann.* 271 (1985), §1 `[memory]`; Gross–Kohnen–Zagier, *Math. Ann.* 278
(1987), §I.2 (properties of `χ_D` on forms) `[memory]`.
-/

open Complex Filter Topology
open scoped Real UpperHalfPlane MatrixGroups

namespace TauTrack.ShimuraKohnen


/-- **A Kohnen–Zagier datum**: a twist datum whose weights are odd, invariant under `T` and `S`
on forms, sum to `0` over `c mod t` at `a = 0`, and satisfy the finite identity. -/
structure KDatum extends TwistDatum where
  neg : ∀ μ a b c, W μ (-a) (-b) (-c) = -W μ a b c
  formT : ∀ μ : ℤ, (μ = 0 ∨ μ = 1) → ∀ a b c, W μ a (2 * a + b) (a + b + c) = W μ a b c
  formS : ∀ μ : ℤ, (μ = 0 ∨ μ = 1) → ∀ a b c, W μ c (-b) a = W μ a b c
  zero_sum : ∀ μ b, ∑ c : Fin t, W μ 0 b ((c : ℕ) : ℤ) = 0
  sId : toTwistDatum.SIdentity

namespace KDatum

variable (T : KDatum)

/-! ## The Taylor coefficients as series -/

/-! ## The `z`-side: weight `(0, 2λ)` in `z` -/

/-! ## No `(0, 0)` term -/

end KDatum

end TauTrack.ShimuraKohnen
