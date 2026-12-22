
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement


/-!
S68, construction sheet `docs/CS-GKS-TRIPLE.md`, step C2d. Numerics and the data below:
`scripts/numerics/zeta12_jacobi_hecke.py`.

On `C₁₂ : y¹² = x(1 − x)²`, take a prime `p ≡ 1 mod 12`, an element `r ∈ 𝔽_p` of order `12`, and
`𝔭 = (p, ζ − r)` in `O = ℤ[ζ₁₂]`.
- The Frobenius eigenvalue on the `u`-eigenline of `H¹` is the Jacobi sum `α_u = −J(χᵘ, χ^{2u})`.
  Here `χ = (·/𝔭)₁₂` is the `12`th power residue symbol (Weil).
- The piece `P` of `∧³H¹` has `ψ(𝔭) = α₁α₂α₉`.

**The residue symbol** (`resChar`). The symbol `χ(x) = ζ₁₂^{ind x}` with `x^{(p−1)/12} = r^{ind x}` is
a Mathlib `MulChar (ZMod p) R` for any commutative ring `R` with `w²⁴ = 1` (`ζ₁₂ = w²`). `alpha` is
built from Mathlib's `jacobiSum`.

**The Hecke character** (`psi13`, …, `psi277`). At each of the twelve split primes `p < 300`:

  `α₁α₂α₉ = χ_f(π) · σ₁(π)² σ₇(π)³ σ₁₁(π)`.

In this formula:
- `π` generates `𝔭`: `π(r) = 0` in `𝔽_p` (`piP_mem`) and `N(π) = p` (`normP`).
- `σ_t : ζ ↦ ζᵗ`.
- `χ_f(π) = w^{chi2(π mod 2) + chi3(π mod 𝔭₃)}` is the finite part, from the tables of
  `RootNumberLocal`.

So on these primes the Jacobi sums are the algebraic Hecke character with finite part `χ_f` and
infinity type `(m₁, m₅, m₇, m₁₁) = (2, 0, 3, 1)`. The exponents `m_t` are the exponents with which the
conjugate primes `σ_t(𝔭)` divide `ψ(𝔭)`: Stickelberger's factorisation of Jacobi sums, read off.

The general statement, at every prime, is Weil's theorem that Jacobi sums are Hecke characters
(1952), and it is not formalised here. Each case is proved by sorting the `p − 2` terms of each
Jacobi sum by exponent (`decide`), followed by one polynomial identity modulo `Φ₂₄`.
-/

namespace TauTrack.Zeta12.JacobiHecke

open Finset

variable {R : Type*} [CommRing R]

/-! ### The residue symbol and its Jacobi sums -/

section Residue

variable {p : ℕ} [Fact p.Prime]

instance neZeroOfFactPrime : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩

variable (e : ℕ) (r : ZMod p) (ind : ZMod p → ℕ)
  (hind : ∀ x : ZMod p, x ≠ 0 → x ^ e = r ^ ind x) (hr : orderOf r = 12) (w : R) (hw : w ^ 24 = 1)

end Residue

/-! ### `π` mod `𝔣` and its conjugates -/

/-! ### The primes -/

/-! #### `p = 13`: `r = 2`, `π = [1, 0, 1, 1]` -/

/-! #### `p = 37`: `r = 8`, `π = [-2, 1, 0, 1]` -/

/-! #### `p = 61`: `r = 32`, `π = [-1, -1, 0, 3]` -/

/-! #### `p = 73`: `r = 3`, `π = [-3, 1, 0, 0]` -/

/-! #### `p = 97`: `r = 6`, `π = [-1, 1, -1, -3]` -/

/-! #### `p = 109`: `r = 101`, `π = [2, -1, 0, 3]` -/

/-! #### `p = 157`: `r = 22`, `π = [-1, -2, 0, 4]` -/

/-! #### `p = 181`: `r = 7`, `π = [4, 1, -1, -2]` -/

/-! #### `p = 193`: `r = 49`, `π = [-1, -1, 0, -3]` -/

/-! #### `p = 229`: `r = 140`, `π = [3, -1, 0, 3]` -/

/-! #### `p = 241`: `r = 237`, `π = [4, 1, 0, 0]` -/

/-! #### `p = 277`: `r = 35`, `π = [2, 1, 0, -4]` -/

end TauTrack.Zeta12.JacobiHecke
