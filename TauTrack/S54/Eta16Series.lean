
import TauTrack.S54.Eta32Series


/-!
`eta16Series = q·P(q⁴)⁶`, the `q`-expansion of the eta power `η(4z)⁶` (weight 3, level 16; the CM
form of the Hecke character `ψ²` of `ℚ(i)`, `S41/GaussianHecke.lean`). It is `q·(P(q⁴)³)²`, the
square of Jacobi's identity with `x = q²` (`TripleSpecial.lean`). So

**`c(N + 1) = Σ (−1)^{j+j'}·(j − M')(j' − M')`** over `j, j' ≤ 2M'` with
`2((j − M')(j − M' + 1) + (j' − M')(j' − M' + 1)) = N`

(`coeff_eta16Series`). With `A = 2(j − M') + 1`, `B = 2(j' − M') + 1` the condition is
`A² + B² = 2(N + 1)`.

S54 strand C, stage 6 (the Hodge rung on the eta side).
-/

open PowerSeries Finset

namespace TauTrack.S54

open Triple

/-- The integer power series `q∏(1 − q^{4n})⁶`, the `q`-expansion of `η(4z)⁶`. -/
noncomputable def eta16Series : ℤ⟦X⟧ :=
  X * (expand 4 (by norm_num) (pentagonalSeries ℤ)) ^ 6

end TauTrack.S54
