/-
Copyright (c) 2024 David Kurniadi Angdinata. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Kurniadi Angdinata, Junyan Xu

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.NumberTheory.EllipticDivisibilitySequence
public import Mathlib.Algebra.Group.Action.Units
public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.DvdSequence
public import Mathlib.Data.Nat.EvenOddRec
public import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases
public import Backport.Patch.Mathlib.Algebra.Algebra.Hom
public import Backport.Patch.Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Backport.Patch.Mathlib.Algebra.FreeMonoid.Basic
public import Backport.Patch.Mathlib.Algebra.Group.Prod
public import Backport.Patch.Mathlib.Algebra.MonoidAlgebra.Defs
public import Backport.Patch.Mathlib.Algebra.Order.Group.Action
public import Backport.Patch.Mathlib.Algebra.Polynomial.Basic
public import Backport.Patch.Mathlib.Algebra.Polynomial.Coeff
public import Backport.Patch.Mathlib.Algebra.Ring.Equiv
public import Backport.Patch.Mathlib.Algebra.Ring.Parity
public import Backport.Patch.Mathlib.Algebra.Ring.Prod
public import Backport.Patch.Mathlib.Algebra.Ring.Subsemiring.Basic
public import Backport.Patch.Mathlib.Algebra.Ring.Subsemiring.Defs
public import Backport.Patch.Mathlib.Basic.Unique
public import Backport.Patch.Mathlib.Data.Fin.Tuple.Sort
public import Backport.Patch.Mathlib.Data.Subtype
public import Backport.Patch.Mathlib.Logic.Equiv.Prod
public import Backport.Patch.Mathlib.Logic.Equiv.Set
public import Backport.Patch.Mathlib.Order.Fin.Basic
public import Backport.Patch.Mathlib.Order.Hom.Basic
public import Backport.Patch.Mathlib.Order.RelIso.Basic
public import Backport.Patch.Mathlib.Order.Setoid.Basic

/- Declarations of `Mathlib.NumberTheory.EllipticDivisibilitySequence` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


/-!
# Elliptic divisibility sequences

This file defines the predicates for a sequence to be an elliptic net or an elliptic divisibility
sequence, as well as the canonical example of a normalised elliptic divisibility sequence.

## Mathematical background

Let `R` be a commutative ring, and let `W` be a sequence of elements in `R` indexed by `ℤ`. The
*elliptic relator* `ER(p, q, r, s) ∈ R` associated to `W` is given for all `p, q, r, s ∈ ℤ` by
`ER(p, q, r, s) := W(p+q+s)W(p-q)W(r+s)W(r) - W(p+r+s)W(p-r)W(q+s)W(q) + W(q+r+s)W(q-r)W(p+s)W(p)`.
Call `W` an *elliptic net* if it satisfies the *elliptic relation* `ER(p, q, r, s) = 0` for all
`p, q, r, s ∈ ℤ`. By a change of variables, `ER` is related to the symmetric relation `ERₐ` (see
`IsEllipticNet.rel_eq` and `IsEllipticNet.atomRel_eq`), where `ERₐ(a, b, c, d) ∈ R` is given for all
`a, b, c, d ∈ ℤ` by `ERₐ(a, b, c, d) := Wₐ(a, b)Wₐ(c, d) - Wₐ(a, c)Wₐ(b, d) + Wₐ(a, d)Wₐ(b, c)`
defined in terms of *elliptic atoms* `Wₐ(a, b) := W((a + b) / 2)W((a - b) / 2)`.

As a special case, `W` is an *elliptic sequence* if it satisfies `ER(p, q, r, 0) = 0` for all
`p, q, r ∈ ℤ`. It is a *divisibility sequence* if it satisfies `W(k) ∣ W(n * k)` for all `k, n ∈ ℤ`,
and an *elliptic divisibility sequence* (EDS) if it is a divisibility sequence that is elliptic. If
`W` is an EDS, then `x • W` is also an EDS for any `x ∈ R`. It turns out that any EDS `W` can be
normalised such that `W(1) = 1`, in which case it can be characterised completely by

* the *even relations* `ER(m + 1, m - 1, 1, 0) = 0` for all `m ∈ ℤ`, or in other words that
  `W(2m)W(2) = W(m - 1)²W(m)W(m + 2) - W(m - 2)W(m)W(m + 1)²` for all `m ∈ ℤ`, and
* the *odd relations* `ER(m + 1, m, 1, 0) = 0` for all `m ∈ ℤ`, or in other words that
  `W(2m + 1) = W(m + 2)W(m)³ - W(m - 1)W(m + 1)³` for all `m ∈ ℤ`,

with initial values `W(0) = 0`, `W(1) = 1`, `W(2) = b`, `W(3) = c`, and `W(4) = d * b` for some
`b, c, d ∈ R`. This will be called the *canonical example of a normalised EDS* in this file.

Some examples of EDSs include
* the identity sequence,
* certain terms of Lucas sequences, and
* division polynomials of elliptic curves.

## Main definitions

* `IsEllipticNet.atom`: the elliptic atom `Wₐ(a, b)` indexed by `ℤ`.
* `IsEllipticNet.atomRel`: the elliptic relator `ERₐ(a, b, c, d)` indexed by `ℤ`.
* `IsEllipticNet.rel`: the elliptic relator `ER(p, q, r, s)` indexed by `ℤ`.
* `IsEllipticNet`: a sequence indexed by `ℤ` is an elliptic net.
* `IsEllipticSequence`: a sequence indexed by `ℤ` is an elliptic sequence.
* `IsEllipticDvdSequence`: a sequence indexed by `ℤ` is an EDS.
* `preNormEDS'`: the auxiliary sequence for a normalised EDS indexed by `ℕ`.
* `preNormEDS`: the auxiliary sequence for a normalised EDS indexed by `ℤ`.
* `complEDS₂`: the 2-complement sequence for a normalised EDS indexed by `ℕ`.
* `normEDS`: the canonical example of a normalised EDS indexed by `ℤ`.
* `complEDS'`: the complement sequence for a normalised EDS indexed by `ℕ`.
* `complEDS`: the complement sequence for a normalised EDS indexed by `ℤ`.

## Main statements

* `IsEllipticDvdSequence.normEDS`: `normEDS` satisfies `IsEllipticDvdSequence`.
* `IsEllipticDvdSequence.eq_smul_normEDS`: a sequence satisfying `IsEllipticDvdSequence` is a
  scalar multiple of `normEDS`.

## Implementation notes

The elliptic relator is identical to the elliptic net recurrence defined by Stange, except that the
final term in the latter is negated. This unifies the definitions of Stange's elliptic nets and
Ward's elliptic sequences without requiring the sequence to be an odd function.

The normalised EDS `normEDS b c d n` is defined in terms of the auxiliary sequence
`preNormEDS (b ^ 4) c d n`, which are equal when `n` is odd, and which differ by a factor of `b`
when `n` is even. This coincides with the definition in the references since both agree for
`normEDS b c d 2` and for `normEDS b c d 4`, and the correct factors of `b` are removed in
`normEDS b c d (2 * (m + 2) + 1)` and in `normEDS b c d (2 * (m + 3))`.

One reason is to avoid the necessity for ring division by `b` in the inductive definition of
`normEDS b c d (2 * (m + 3))`. The idea is that it can be shown that `normEDS b c d (2 * (m + 3))`
always contains a factor of `b`, so it is possible to remove a factor of `b` *a posteriori*, but
stating this lemma requires first defining `normEDS b c d (2 * (m + 3))`, which requires having this
factor of `b` *a priori*. Another reason is to allow the definition of univariate `n`-division
polynomials of elliptic curves, omitting a factor of the bivariate `2`-division polynomial.

## References

* [K Stange, *Elliptic Nets and Elliptic Curves*][stange2011]
* [M Ward, *Memoir on Elliptic Divisibility Sequences*][ward1948]
* [J Xu, *On Elliptic Sequences over Commutative Rings*][xu2026]

## Tags

elliptic net, elliptic divisibility sequence
-/

@[expose] public section

open scoped nonZeroDivisors

variable {R S : Type*} [CommRing R] [CommRing S] (W : ℤ → R) {F : Type*} [FunLike F R S]
  [RingHomClass F R S] (f : F)

namespace IsEllipticNet

lemma atom_mul_atomRel (a b c d e f : ℤ) {u v w x y z : R} (h : u + v + w + x + y + z = 0) :
    (u + v) * atom W a b * atomRel W c d e f - (u + w) * atom W a c * atomRel W b d e f +
    (u + x) * atom W a d * atomRel W b c e f - (u + y) * atom W a e * atomRel W b c d f +
    (u + z) * atom W a f * atomRel W b c d e + (v + w) * atom W b c * atomRel W a d e f -
    (v + x) * atom W b d * atomRel W a c e f + (v + y) * atom W b e * atomRel W a c d f -
    (v + z) * atom W b f * atomRel W a c d e + (w + x) * atom W c d * atomRel W a b e f -
    (w + y) * atom W c e * atomRel W a b d f + (w + z) * atom W c f * atomRel W a b d e +
    (x + y) * atom W d e * atomRel W a b c f - (x + z) * atom W d f * atomRel W a b c e +
    (y + z) * atom W e f * atomRel W a b c d = 0 := by
  simp only [atomRel]
  grind only

variable {W} in
lemma atomRel_perm (odd : W.Odd) (σ : Equiv.Perm <| Fin 4) (a b c d : ℤ) :
    σ.sign • atomRel W (![a, b, c, d] <| σ 0) (![a, b, c, d] <| σ 1) (![a, b, c, d] <| σ 2)
      (![a, b, c, d] <| σ 3) = atomRel W a b c d := by
  induction σ using Equiv.Perm.swap_induction_on' with
  | one => simp
  | mul_swap σ x y _ _ => fin_cases x <;> fin_cases y <;> simp [Equiv.swap_apply_def] <;>
      grind only [neg_atomRel₁₂, neg_atomRel₂₃, neg_atomRel₃₄, smul_neg]

variable {W} in
lemma atomRel_of_even_odd (neg : W.Odd) (one : W 1 ∈ R⁰) (two : W 2 ∈ R⁰)
    (even : ∀ m : ℤ, atomRel W (2 * m + 2) (2 * m - 2) 2 0 = 0)
    (odd : ∀ m : ℤ, atomRel W (2 * m + 2) (2 * m) 2 0 = 0) {a b c d : ℤ}
    (parity : [a, b, c, d].Pairwise (· % 2 = · % 2)) : atomRel W a b c d = 0 := by
  wlog _ : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d generalizing a b c d with h
  · exact atomRel_abs neg .. ▸ h (parity.map _ <| by grind) <| by simp
  wlog _ : d ≤ c ∧ c ≤ b ∧ b ≤ a generalizing a b c d with h
  · rw [← atomRel_perm neg (Tuple.sortDesc ![a, b, c, d]) a b c d, smul_eq_zero_iff_eq]
    refine h (parity.perm (Equiv.Perm.ofFn_comp_perm _ ![a, b, c, d]).symm .symm) ?_ ?_
    · split_ands <;> apply (fun i ↦ by fin_cases i <;> simp <;> omega : 0 ≤ ![a, b, c, d])
    · split_ands <;> exact Tuple.antitone_sortDesc _ <| by decide
  wlog _ : d < c ∧ c < b ∧ b < a
  · rcases (by omega : a = b ∨ b = c ∨ c = d) with rfl | rfl | rfl <;>
      simp [pow_mem two 3 |>.right (W 0) <| by grind only [atomRel_same₂₃, atom, odd 1]]
  replace parity : a % 2 = b % 2 ∧ b % 2 = c % 2 ∧ c % 2 = d % 2 := by grind
  induction hn : 4 * a + b + c + d using @Int.strongRec 0 generalizing a b c d with
  | lt => omega
  | ge _ _ ih =>
    replace ih (a b c d : ℤ) := (@ih (4 * a + b + c + d) · a b c d)
    wlog _ : c = a % 2 + 2
    · have ha : atom W (a % 2 + 2) (a % 2) ∈ R⁰ := by grind only [atom, mul_mem]
      exact ha.left _ <| by grind (genLocal := 0) [atom_same, atomRel_same₃₄,
        atomRel.eq_def W a b c, @atom_mul_atomRel R _ W a b c (max d <| a % 2 + 2)
          (min d <| a % 2 + 2) (a % 2) 0 0 0 (-1) 0 1 <| by norm_num1, = (ih)]
    wlog _ : a = b + 2
    · grind (genLocal := 0) [=_ atomRel_neg₄, @atomRel_avg_sub R _ W a b c d <| by grind, = (ih)]
    grind [odd (b / 2), atomRel_neg₄ W a b c d, atomRel_avg_sub W (by simp) |>.trans (even (a / 2))]

end IsEllipticNet

namespace IsEllipticNet

variable {W}

/-- If a sequence satisfies the even and odd elliptic relations, then it is an elliptic net. -/
theorem of_even_odd (neg : W.Odd) (one : W 1 ∈ R⁰) (two : W 2 ∈ R⁰)
    (even : ∀ m : ℤ, rel W (m + 1) (m - 1) 1 0 = 0) (odd : ∀ m : ℤ, rel W (m + 1) m 1 0 = 0) :
    IsEllipticNet W := fun _ _ _ _ ↦ by
  simp_rw [rel_eq] at *
  apply atomRel_of_even_odd <;> grind

end IsEllipticNet

namespace IsEllipticSequence

open IsEllipticNet

variable {W}

protected lemma zero (h : IsEllipticSequence W) (two : W 2 ∈ R⁰) : W 0 = 0 :=
  pow_mem two 3 |>.right _ <| by grind only [rel, h 1 1 2]

/-- An elliptic sequence is an odd function. -/
protected lemma neg (h : IsEllipticSequence W) (one : W 1 ∈ R⁰) (two : W 2 ∈ R⁰) : W.Odd := by
  refine fun m ↦ eq_neg_of_add_eq_zero_left ?_
  rcases m.even_or_odd' with ⟨m, rfl | rfl⟩ <;> apply pow_mem (mul_mem one two) 3 |>.right <;>
  grind only [rel, h (1 - m) (1 + m) 2, h (1 + m) (1 - m) 2, h (-m) (m + 1) 1, h (1 + m) (-m) 1]

end IsEllipticSequence

namespace IsEllipticDvdSequence

variable {W}

end IsEllipticDvdSequence

variable (b c d : R)


section NormEDS

lemma normEDS_rel_even (m : ℤ) : IsEllipticNet.rel (normEDS b c d) (m + 1) (m - 1) 1 0 = 0 := by
  simp [IsEllipticNet.rel_even, normEDS_even]

lemma normEDS_rel_odd (m : ℤ) : IsEllipticNet.rel (normEDS b c d) (m + 1) m 1 0 = 0 := by
  simp [IsEllipticNet.rel_odd, normEDS_odd]

end NormEDS

section ComplEDS

variable (k : ℤ)

end ComplEDS


variable {W} in
protected lemma IsEllipticSequence.ext {V : ℤ → R} (hW : IsEllipticSequence W)
    (hV : IsEllipticSequence V) (one : W 1 ∈ R⁰) (two : W 2 ∈ R⁰) (h1 : W 1 = V 1) (h2 : W 2 = V 2)
    (h3 : W 3 = V 3) (h4 : W 4 = V 4) : W = V :=
  funext fun n ↦ by induction n using Int.negInduction with
  | nat n =>
    refine normEDSRec (by grind [hW.zero, hV.zero]) h1 h2 h3 h4 (fun m ↦ ?_) (fun m ↦ ?_) n <;>
      intros <;> refine sub_eq_zero.mp <| pow_mem (mul_mem one two) 3 |>.right _ ?_ <;>
        grind only [IsEllipticNet.rel, hW (m + 4) (m + 2) 1, hV (m + 4) (m + 2) 1,
          hW (m + 3) (m + 2) 1, hV (m + 3) (m + 2) 1]
  | neg hn n => rw [hW.neg one two, hV.neg (h1 ▸ one) (h2 ▸ two), hn]

open Polynomial in
/-- The canonical normalised EDS is an elliptic net. -/
theorem IsEllipticNet.normEDS : IsEllipticNet <| normEDS b c d := by
  suffices h : IsEllipticNet <| _root_.normEDS (X : R[X]) (C c) (C d) by
    convert h.comp <| evalRingHom b
    simp_rw [Function.comp_def, map_normEDS, coe_evalRingHom, eval_X, eval_C]
  exact of_even_odd (normEDS_neg X _ _) (by simp) (by simp [X_mem_nonZeroDivisors])
    (normEDS_rel_even _ _ _) (normEDS_rel_odd _ _ _)

/-- The canonical normalised EDS is an elliptic sequence. -/
theorem IsEllipticSequence.normEDS : IsEllipticSequence <| normEDS b c d :=
  IsEllipticNet.normEDS b c d |>.isEllipticSequence

@[simp]
lemma normEDS_two_three_two (n : ℤ) : normEDS 2 3 2 n = n :=
  congrFun (g := id) (by apply IsEllipticSequence.ext <;>
    simp [IsEllipticSequence.normEDS, IsEllipticSequence.id]) n

open MvPolynomial in
lemma normEDS_mul_complEDS (m n : ℤ) :
    normEDS b c d m * complEDS b c d m n = normEDS b c d (n * m) := by
  let N (m : ℤ) : MvPolynomial (Fin 3) ℤ := normEDS (X 0) (X 1) (X 2) m
  suffices hN : N m * complEDS (X 0) (X 1) (X 2) m n = N (n * m) by
    simpa [N] using congr(aeval ![b, c, d] $hN)
  by_cases hm : m = 0
  · simp [N, hm]
  induction n using Int.negInduction with
  | nat n => induction n using complEDSRec with
    | zero | one => simp [N]
    | even => rw [Nat.cast_mul, Nat.cast_ofNat, complEDS_even]; grind only [normEDS_mul_complEDS₂]
    | odd k ih₁ ih₂ =>
      apply mul_left_cancel₀ (a := N m) fun h ↦ hm <| by simpa [N] using congr(eval ![2, 3, 2] $h)
      grind [complEDS_odd _ _ _ m <| k + 1, normEDS_one, IsEllipticNet.rel,
        IsEllipticSequence.normEDS (@X ℤ _ _ (0 : Fin 3)) (X 1) (X 2) ((k + 2) * m) ((k + 1) * m) 1]
  | neg h n => simpa [N] using h n
