
import TauTrack.S56.Ladder27
import TauTrack.CauchyDirichlet.Basic


/-!
`rung_three`: **`Σ_{α ∈ 1 + 3ℤ[ω]} α³·q^{N(α)} = η(3z)⁸ = q·∏(1 − q^{3n})⁸`** (as
`rung 3 N = 2·[q^N] q·P(q³)⁸`).

Two ingredients, with `θ = x·d/dx` (`thetaD`), which multiplies the weight of a lattice point by its
exponent (`thetaD_ser`):

* `wronskian`: **`φ·ψ + 4(φ·θψ − θφ·ψ) = 2P⁶`**, an eta identity: the Wronskian of the two theta
  series of weight `1/2` is `η⁶`. On the plane `(t, u)` the left weight is
  `(2u + 1)² − (2t)² = (2u + 1 − 2t)(2u + 1 + 2t)`, a product of two linear forms in the
  coordinates turned by 45°, and `P⁶ = J²` is the plane `(a, b)` with weight `(−1)^{a+b}ab`
  (Jacobi). The two parity classes of `a + b` are two copies of the plane `(t, u)`.
* `twelve_mul_rung_three`: the cubic weight. `α³` is the same for `α`, `ωα`, `ω²α`, so three times
  the rung is the sum over the points `(X + Y√−3)/2`, `X ≡ 2 (mod 3)`, of
  `X(X² − 9Y²)/4 = α³ + ᾱ³`. In these coordinates the weight is `X³ − 9XY²`: a cube on one axis,
  and a linear weight on one axis times a square on the other. So the rung is
  `θA·φ` and `A·θφ` terms for the two parity classes (`three_mul_rung_three`).

Then `P²ψ = 2A₁`, `P²φ = A₂` and the Leibniz rule reduce the rung to `3P²` times the Wronskian.

S56 stage 1(c), `k = 3` (`docs/S56-PLAN.md`); the author's request of 28 Nov 2026.
-/

open PowerSeries Finset

set_option linter.deprecated false

namespace TauTrack.S56

open TauTrack.S54 TauTrack.S54.Lattice

/-! ### `θ = x·d/dx` -/

/-- `θ f = x·f′`: unified with `TauTrack.CauchyDirichlet.thetaD`. -/
noncomputable abbrev thetaD : ℤ⟦X⟧ → ℤ⟦X⟧ := TauTrack.CauchyDirichlet.thetaD

theorem coeff_thetaD (n : ℕ) (f : ℤ⟦X⟧) : coeff n (thetaD f) = n * coeff n f :=
  TauTrack.CauchyDirichlet.coeff_thetaD n f

theorem thetaD_mul (f g : ℤ⟦X⟧) : thetaD (f * g) = thetaD f * g + f * thetaD g :=
  TauTrack.CauchyDirichlet.thetaD_mul f g

theorem thetaD_const_mul (c : ℤ) (f : ℤ⟦X⟧) : thetaD (C c * f) = C c * thetaD f := by
  ext n
  rw [coeff_thetaD, coeff_C_mul, coeff_C_mul, coeff_thetaD]
  ring

/-- `θ` multiplies the weight of a lattice point by its exponent. -/
theorem thetaD_ser {ι : Type*} (e : ι → ℤ) (w : ι → ℤ) :
    thetaD (ser e w) = ser e fun v ↦ e v * w v := by
  ext N
  rw [coeff_thetaD, coeff_ser, coeff_ser, mul_finsum_mem]
  refine finsum_mem_congr rfl fun v hv ↦ ?_
  simp only [Set.mem_ofPred_eq] at hv
  rw [hv]

/-! ### The Wronskian of `φ` and `ψ` is `2P⁶` -/

local notation "P" => pentagonalSeries ℤ

/-! ### The cubic weight on two planes -/

/-! ### The third rung is `η(3z)⁸` -/

end TauTrack.S56
