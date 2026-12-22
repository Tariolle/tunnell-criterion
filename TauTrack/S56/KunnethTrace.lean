
import TauTrack.S56.Ladder32
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.Algebra.Lie.Derivation.Basic
import Mathlib.Algebra.Lie.NonUnitalNonAssocAlgebra
import Mathlib.Algebra.Lie.Submodule
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.LinearAlgebra.CliffordAlgebra.Grading
import Mathlib.Algebra.Lie.OfAssociative
import Backport.Mathlib.LinearAlgebra.ExteriorPower.WedgePairing
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Alternating.Curry
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.Data.Fintype.Sort
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Hom.PowersetCard
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Set.PowersetCard
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.Dual.BaseChange
import Backport.Mathlib.LinearAlgebra.ExteriorAlgebra.BaseChange
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Algebra.Algebra.Operations
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Backport.Patch.Mathlib.Algebra.Lie.Ideal
import Backport.Patch.Mathlib.Algebra.Star.MonoidHom
import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
import Backport.Patch.Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Backport.Patch.Mathlib.Order.Hom.PowersetCard


/-!
If an operator on a plane has eigenvalues `u`, `v` (`u + v = A`, `u·v = N`), then on the sum of `n`
copies of the plane each eigenvalue occurs `n` times, and its traces on the exterior powers are the
coefficients of `(1 + ut)ⁿ(1 + vt)ⁿ = (1 + A·t + N·t²)ⁿ`.

**What is defined here is this polynomial**, `kunnethPoly n A N`, and its coefficients
`kunnethTr n k A N`. Nothing in this file is étale cohomology. The reading "`kunnethTr n k a_p p`
is the trace of Frobenius on `Hᵏ(Eⁿ)`" is Künneth's formula `Hᵏ(Eⁿ) = Λᵏ(H¹(E)^{⊕n})`, by hand.

* `kunnethTr_even`, `kunnethTr_odd`: **`[t^{2q}] = C(n,q)²·N^q + Σ_{d=1}^{q} C(n,q−d)·C(n,q+d)·
  N^{q−d}·t_{2d}(A, N)`**, and the same with odd indices, where `t_m = uᵐ + vᵐ` is the integer
  recurrence `tr` of `Ladder27.lean`. The first term is the part on which the operator is `N^q`;
  its multiplicity is `C(n,q)²`.
* `kunnethTr_four_*`: `n = 4` written out: `[t²] = 16N + 6t₂`, `[t⁴] = 36N² + 16N·t₂ + t₄`.
* `kunnethTr_rank`: at `(A, N) = (2, 1)` the coefficient is `C(2n, k)`, the rank of `Λᵏ`.
* `kunnethTr_inert_even`, `kunnethTr_inert_odd`: at `A = 0`, `[t^{2q}] = C(n,q)·N^q`, odd ones `0`.
* `sum_kunnethTr`: `Σ (−1)ᵏ [tᵏ] = (1 − A + N)ⁿ`; `sum_kunnethTr_curve32`, `_curve27`: with
  `A = a_p`, `N = p` this is `#E(𝔽_p)ⁿ`.
* `kunnethTr_four_two_hodge`, `kunnethTr_four_four_hodge`: **the multiplicities 16 and 36 are the
  dimensions of the rational classes of type `(1,1)` and `(2,2)` of `E_i⁴`**
  (`finrank_rationalHodge_Ei_four_one`, `_two`, S52).
* `rung4_eq_two_tr`, `rung_eq_two_tr`: at a split prime, `rung k p = 2·t_k(a_p, p)` with `a_p` the
  trace of Frobenius of the curve; `two_kunnethTr_even_split32`, `_split27`: **`2·[t^{2q}]` at
  `(a_p, p)` is `2·C(n,q)²·p^q` plus the rungs `2d`, `d = 1, …, q`, with multiplicities**;
  `n = 4`: `2·[t²] = 32p + 6·rung 2 p`, `2·[t⁴] = 72p² + 16p·rung 2 p + rung 4 p`.
* `frobeniusTrace_curve32_inert`, `frobeniusTrace_curve27_inert`: `a_p = 0` off `p ≡ 1` (from the
  first rung and S54's `a_p = c_p`); `kunnethTr_curve32_inert`, `_curve27_inert`:
  `[t^{2q}] = C(n,q)·p^q` there.
* `inert_multiplicities_four`: the arithmetic of the two eigenvalues `±p^q` at `A = 0`, `n = 4`:
  `16 + 12 = C(8,2)`, `16 − 12 = C(4,1)`; `38 + 32 = C(8,4)`, `38 − 32 = C(4,2)`.
* `hodge_four_one_eq`, `hodge_four_two_eq`: the two counts of S52 side by side:
  `16 = 10 + 6` and `36 = (20 + 1) + 15`, where 10 and 20 are the dimensions of the classes of `E⁴`
  killed by `sl₂` (`finrank_hodge_E_four_two`, `_four`: `E` without CM).

By hand, checked by `scripts/numerics/s56_kunneth.py` (K4), not in Lean: an inert Frobenius acts on
`H¹` as `√(−p)·R` with `R` a reflection anticommuting with `J`; on the 16 classes of `H²(E_i⁴)` it
is `+p` on 10 (the classes killed by `sl₂`, those defined over `ℚ`) and `−p` on 6; on the 36
classes of `H⁴` it is `+p²` on 21 and `−p²` on 15, and the 20 classes killed by `sl₂` lie in the 21.

S56 stage 3 (`docs/S56-PLAN.md`).
-/

open Polynomial Finset

namespace TauTrack.S56

open TauTrack.S54 Module

/-! ### The generating polynomial -/

section Ring

variable {R : Type*} [CommRing R]

end Ring

/-! ### Sorting the antidiagonal around its middle -/

/-! ### The coefficients in the rungs -/

/-! ### `n = 4` -/

/-! ### The rank, the case `A = 0`, the alternating sum -/

/-! ### Against the Hodge counts of `E_i⁴` (S52) -/

/-! ### At the primes: the ladder at `i` -/

/-- `a_p(E_i) = 0` unless `p ≡ 1 (mod 4)`: the first rung is empty there. (At `p = 2`, the prime of
bad reduction, this is a statement about the number `p + 1 − #` only.) -/
theorem frobeniusTrace_curve32_inert (p : ℕ) [Fact p.Prime] (h : p % 4 ≠ 1) :
    (curve32 (ZMod p)).frobeniusTrace = 0 := by
  have h1 := rung4_one p
  rw [rung4_of_mod_four 1 h, ← frobeniusTrace_curve32_eq_coeff p] at h1
  omega

/-! ### At the primes: the ladder at `ρ` -/

/-! ### The point count -/

end TauTrack.S56
