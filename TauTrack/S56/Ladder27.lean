
import TauCeti.NumberTheory.MulChar.Orthogonality
import TauCeti.NumberTheory.MulChar.Cyclic
import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauTrack.S54.Level27Series
import TauTrack.S54.Eta16Series
import TauTrack.S54.Modularity32
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.NumberTheory.LegendreSymbol.Basic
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
The lattice points are `α = (A + B√−27)/2 ∈ 1 + 3ℤ[ω]`, with trace `A` and norm
`N = (A² + 27B²)/4` (`heckeFibre N`, `Hodge27.lean`). For every `k`,

`rung k N = Σ_{α of norm N} (αᵏ + ᾱᵏ)`,

where `αᵏ + ᾱᵏ = tr k A N` is the integer polynomial in the trace and the norm given by
`t₀ = 2`, `t₁ = A`, `t_{k+2} = A·t_{k+1} − N·t_k` (`tr`, `tr_eq_pow`). Since the set of points is
stable under conjugation, `rung k N = 2·Σ_α αᵏ`: twice the `N`-th coefficient of the `k`-th rung
`F_k = Σ_α αᵏ q^{N(α)}`.

* `rung_one`, `rung_two`: `F₁ = η(3z)²η(9z)²` (the curve) and `F₂ = η(3z)²η(9z)²·Θ_hex(3z)` (the
  surface `E × E`), from S54.
* `rung_prime`: **at a prime `p` with `4p = a² + 27d²`, `a ≡ 2 (mod 3)`, `rung k p = 2·t_k(a, p)`**;
  `rung_of_mod_three`: `rung k N = 0` unless `N ≡ 1 (mod 3)`.
* `rung_frobenius`: **for a prime `p ≡ 1 (mod 3)` there is `π ∈ ℂ` with `π + π̄ = a_p(E_ρ)`,
  `π·π̄ = p`, and for every `k`, the `p`-th coefficient of `F_k` is `πᵏ + π̄ᵏ`** (as
  `rung k p = 2(πᵏ + π̄ᵏ)`); `frobenius_pow`: `a_pᵏ = Σ_j C(k, j)·πʲ·π̄^{k−j}`, the trace on
  `H¹(E)^{⊗k}` (Künneth), whose terms with `2j = k` are the `C(k, k/2)` classes with eigenvalue
  `p^{k/2}` and whose other terms pair off into the rungs `k − 2j`.

S56 stage 1(a), (b) (`docs/S56-PLAN.md`).
-/

open PowerSeries Finset

set_option linter.deprecated false

namespace TauTrack.S56

open TauTrack.S54 TauTrack.S54.Lattice

/-- `t_k(A, N) = αᵏ + ᾱᵏ` for `α + ᾱ = A`, `α·ᾱ = N`. -/
def tr : ℕ → ℤ → ℤ → ℤ
  | 0, _, _ => 2
  | 1, A, _ => A
  | k + 2, A, N => A * tr (k + 1) A N - N * tr k A N

theorem tr_eq_pow {R : Type*} [CommRing R] (u v : R) (A N : ℤ) (hA : (A : R) = u + v)
    (hN : (N : R) = u * v) : ∀ k : ℕ, (tr k A N : R) = u ^ k + v ^ k
  | 0 => by simp [tr]; norm_num
  | 1 => by simp [tr, hA]
  | k + 2 => by
    have h1 := tr_eq_pow u v A N hA hN (k + 1)
    have h0 := tr_eq_pow u v A N hA hN k
    rw [tr]
    push_cast
    rw [h1, h0, hA, hN]
    ring

end TauTrack.S56
