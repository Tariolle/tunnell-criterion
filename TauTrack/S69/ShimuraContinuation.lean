
import TauTrack.S69.ShimuraKernel


/-!
S69 stage 5(b) (`docs/S69-RANKIN-SELBERG-P.md`). Let `H = f₁ f̄₂ y³` (`PairingWeight.pairing`)
and `D₁₄₄` TauCeti's fundamental domain for `Γ̄₀(144)` (`ShimuraUnfold.domainN`). For a weight
`φ` on `(ℤ/144)²` put

  `Θ_I(φ, t) = ∫_{D₁₄₄} H(z) y^{−1} G_φ(144z, t) dμ`   (`shimuraTheta`),

with `G_φ` stage 3's theta function (`TwistFE.thetaFE`).

* **Domination** (`lintegral_thetaIntegrand_le`): `D₁₄₄` is the union of the translates
  `γ_q 𝒟ᵒ` over the `Γ̄₀(144)`-cosets (`cosetLift`), and on each translate the theta bound of
  `ShimuraKernel` and `2ab ≤ a² + b²` give
  `∫_{D₁₄₄} |H y^{−1} G_φ(144z, t)| dμ ≤ (Σ|φ|) 144 (πt)^{−1/2} Φ_K(t/(2·144²))`, where `Φ_K` is the
  theta function of the level-one kernel `K(w) = Σ_q (|f₁|² y² + |f₂|² y³)(γ_q w)`
  (`shimuraKernel`, a kernel by cusp decay at every cusp: `isKernel_shimuraKernel`).
* Hence `Θ_I` decays faster than every power (`isBigO_shimuraTheta`), is locally integrable
  (`locallyIntegrableOn_shimuraTheta`), and inherits `Θ_I(φ, 1/x) = 144^{−1} x² Θ_I(φ', x)` from
  `G_φ` (`shimuraTheta_inv`), with `φ'` the symplectic Fourier transform.
* `shimuraFEPair`: a strong `WeakFEPair`, weight `2`, root number `144^{−1}`. Its completion
  `Λ_I(φ, s)` (`shimuraΛ`) is **entire** (`differentiable_shimuraΛ`) with **the functional
  equation `Λ_I(φ, 2 − s) = 144^{−1} Λ_I(φ', s)`** (`shimuraΛ_two_sub`).
* **Fubini** (`shimuraΛ_eq_integral`): for `Re s > 3/2`,
  `Λ_I(φ, s) = ∫_{D₁₄₄} H(z) y^{−1} Λ_φ(144z, s) dμ`; the Mellin weight is dominated by a
  rescaled `t^{σ−3/2} Φ_K(t)` (`integrableOn_mellin_bound`).
* **The Dirichlet side** (`shimuraΛ_eta_eq`): for `φ_η(c, d) = η(d)` (`etaWeight`) and
  `Re s > 5/2`, with stage 4,

    `Λ_I(φ_η, s) = 144^{2s} π^{−s} Γ(s) · 2 L(2s − 1, η) Σ aₙ \bar bₙ (4πn)^{−(s+1)} Γ(s + 1)`.

  So the right side continues to an entire function of `s`. The dual side `Λ_I(φ_η', s)` is
  stage 5(c).
-/

open Complex MeasureTheory Filter Asymptotics UpperHalfPlane Set
open CongruenceSubgroup ModularGroup
open scoped Real ComplexConjugate ENNReal Topology MatrixGroups ModularForm Pointwise

namespace TauTrack.S69.ShimuraContinuation

open TauTrack.RankinSelberg TwistTheta TwistFE ShimuraLink ShimuraKernel ShimuraInputs
  ShimuraUnfold UnfoldGamma0 PairingWeight F1Form PrimitiveSplit

/-! ## The cosets of `Γ̄₀(144)` -/

/-! ## The kernel -/

/-! ## The integrand -/

/-! ## Measurability -/

/-! ## The bound over `D₁₄₄` -/

/-! ## The integrated theta function -/

/-! ## The functional-equation pair -/

/-! ## `Λ_I` is the Shimura integral of `Λ_φ` -/

/-! ## The Dirichlet side -/

end TauTrack.S69.ShimuraContinuation
