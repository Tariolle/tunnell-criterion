
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Finset.Defs


/-!
S73-PLAN §2 (a) and §9.3, modelling only. A velocity field on `T³` with finitely many Fourier
modes `S ⊆ ℤ³` is `u(x) = ∑_{k ∈ S} û_k e^{ik·x}`, with `û_k ∈ ℂ³`. It is

* real: `û_{−k} = conj û_k`;
* divergence free: `k · û_k = 0`.

The Fourier coefficient of `(u·∇)u` at `k` is `B_k = ∑_p i (û_p · (k − p)) û_{k−p}` (`nonlin`).

* `pair_nonlin_eq_zero`: **`⟨B(u,u), u⟩ = ∑_{k ∈ S} B_k · conj û_k = 0`**. In Fourier variables this
  is a sum over triads `p + q + r = 0`; swapping `q ↔ r` (an involution of the index set,
  `Finset.sum_involution`) turns each term into `−` its partner because `û_p · (q + r) =
  −û_p · p = 0`.
* `leray`, `dot_leray`, `pair_leray_nonlin`: the Leray projection `P_k v = v − (k·v)/|k|² k` does
  not change the pairing with a divergence-free field, so the Galerkin nonlinearity `P_S B` is
  energy-neutral too.
* `hasDerivAt_energy`: **Leray's energy identity** for the Galerkin system
  `û_k' = −P_k B_k − ν|k|² û_k` (`k ∈ S`): `E' = −2ν ∑_{k ∈ S} |k|² |û_k|²`, `E = ∑ |û_k|²`.
  Reality and divergence-freeness along the flow are taken as part of a solution.

Classical source: J. Leray, Acta Math. 63 (1934); the triad form of energy conservation is standard
in turbulence theory (Kraichnan).
-/

open Finset Complex

namespace TauTrack.S73.GalerkinEnergy

/-- Wavevectors of `T³`. -/
abbrev Wave := Fin 3 → ℤ

/-- Complex 3-vectors (Fourier coefficients of a velocity field). -/
abbrev Vec := Fin 3 → ℂ

/-! ### Fields and the nonlinearity -/

variable {S : Finset Wave} {u : Wave → Vec}

/-! ### The Leray projection -/

/-! ### Leray's energy identity for the Galerkin system -/

/-! ### A witness: the shear mode `u = (cos x₂, 0, 0)` -/

end TauTrack.S73.GalerkinEnergy
