/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.SModEq.Basic
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.RingTheory.Trace.Defs
import Mathlib.Algebra.CharP.Quotient
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Group.AddChar
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import TauCeti.NumberTheory.MulChar.Basic
public import Backport.Patch.Mathlib.Algebra.Order.Group.Cyclic
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Backport.Patch.Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Endomorphism
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Backport.Patch.Mathlib.Data.Nat.Squarefree
public import Backport.Patch.Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Backport.Patch.Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Backport.Patch.Mathlib.RingTheory.FractionalIdeal.Basic
public import Backport.Patch.Mathlib.RingTheory.Int.Basic
public import Backport.Patch.Mathlib.RingTheory.Localization.NumDen
public import Backport.Patch.Mathlib.RingTheory.Trace.Basic
public import Backport.Patch.Mathlib.RingTheory.Valuation.ValuativeRel.Basic


/-!
This file extends Mathlib's theory of Gauss sums `g(χ, ψ)` in `Mathlib.NumberTheory.GaussSum`:
writing a Gauss sum as a sum over the units (`MulChar.gaussSum_eq_sum_units`), pushing it along a
ring homomorphism of the coefficients (`MulChar.gaussSum_ringHomComp`, the counterpart of
`jacobiSum_ringHomComp`), and four properties over finite fields and rings of prime
characteristic.

Let `χ` be a nontrivial multiplicative character and `ψ` a primitive additive character, both
with complex values. Mathlib's `gaussSum_mul_gaussSum_eq_card` computes
`g(χ, ψ) g(χ⁻¹, ψ⁻¹) = #F`, and `star_gaussSum_eq` identifies `g(χ⁻¹, ψ⁻¹)` with the complex
conjugate of `g(χ, ψ)`. Together they give the classical absolute value `|g(χ, ψ)| = √#F`.

Over a finite commutative ring `R` that is not a field the same absolute value holds once the
shifted sums `g(χ, x ↦ ψ (b * x))` are `χ⁻¹ b` times `g(χ, ψ)` for every `b`, nonunits included.
For a unit `b` this is Mathlib's `gaussSum_mulShift_eq`; for a nonunit `b` it says that the shifted
sum vanishes, which follows from a unit `u` with `b * (u - 1) = 0` and `χ u ≠ 1`. Such units exist
when `χ` is primitive: for Dirichlet characters, and for the residue characters of Hecke
characters of a number field.

Let `l` be a prime and `χ` a character with `χ ^ l = 1`, with values in a domain `R`. Raising to
the `l`-th power is additive modulo `l`, so `g(χ, ψ)^l ≡ g(χ^l, ψ^l) = g(1, ψ^l) ≡ -1` modulo
`l R` as soon as `ψ ^ l` is nontrivial. This is the congruence behind `Φ(P) ≡ -1 (mod l)` for the
`l`-th power `Φ(P)` of the Gauss sum of the `l`-th power residue character.

If instead the coefficients have characteristic `p`, then raising to the power `q = p ^ n` is
additive, so `g(χ, ψ) ^ q = g(χ ^ q, ψ ^ q)`; when `χ ^ q = χ` and `q` is invertible in `F`,
reindexing gives `g(χ, ψ) ^ q = χ⁻¹ (q) g(χ, ψ)`. Read modulo a prime of residue
characteristic `p`, this computes the power residue symbol of `Φ(P)` at a second prime.

If `F` has characteristic `p` and `ψ` is invariant under the Frobenius `x ↦ x ^ p`, as every
additive character factoring through the trace to `𝔽_p` is (`TauCeti.apply_pow_char_of_trace`),
then reindexing the Gauss sum by the Frobenius gives `g(χ ^ p, ψ) = g(χ, ψ)`.

* `MulChar.gaussSum_eq_sum_units`: `g(χ, ψ) = ∑_{x ∈ Rˣ} χ(x) ψ(x)`, as `χ` vanishes off the
  units.
* `TauCeti.norm_gaussSum_of_mul_gaussSum_inv_eq`: `‖g(χ, ψ)‖ = √n` when
  `g(χ, ψ) g(χ⁻¹, ψ⁻¹) = n`.
* `TauCeti.norm_gaussSum`: `‖g(χ, ψ)‖ = √#F`.
* `TauCeti.gaussSum_ne_zero`: `g(χ, ψ) ≠ 0` for every `χ` when `ψ` is primitive and `#F ≠ 0` in
  the coefficients.
* `TauCeti.sum_prod_eq_prod_gaussSum`, `TauCeti.sum_prod_neg_eq_prod_gaussSum`: a sum over `A^ι`
  of products of one-variable factors `ψ(±xᵢ) χᵢ(xᵢ)` is a product of Gauss sums.
* `MulChar.gaussSum_mulShift_eq_zero_of_mul_sub_one_eq_zero`: the Gauss sum against a shift
  `x ↦ ψ (b * x)` vanishes if `b * (u - 1) = 0` for a unit `u` with `χ u ≠ 1`.
* `MulChar.gaussSum_mulShift_eq_inv_mul_gaussSum`: `g(χ, x ↦ ψ (b * x)) = χ⁻¹ b * g(χ, ψ)` for
  every `b` when the characters take values in an integral domain and `χ` is primitive, that is,
  nontrivial on some unit `1 + c * a` for each `a ≠ 0`.
* `MulChar.sum_gaussSum_mulShift`: the sum over all shift parameters factors as
  `(∑ x, χ x) * ∑ a, ψ a`.
* `MulChar.gaussSum_mulShift_eq_ite`: over a finite field the usual shift formula extends
  to zero, with a single exceptional value for the trivial multiplicative character.
* `TauCeti.gaussSum_mul_gaussSum_inv_eq_card_of_forall_mulShift` and
  `TauCeti.norm_gaussSum_of_forall_mulShift`: `g(χ, ψ) g(χ⁻¹, ψ⁻¹) = #R` and `‖g(χ, ψ)‖ = √#R`
  over a finite ring, when the shifted sums are proportional to `χ⁻¹`.
* `TauCeti.gaussSum_pow_modEq_neg_one`: `g(χ, ψ)^l ≡ -1 (mod l)` when `χ ^ l = 1` and
  `ψ ^ l ≠ 1`.
* `TauCeti.gaussSum_pow_char_pow`: `g(χ, ψ) ^ q = χ⁻¹ (q) g(χ, ψ)` when the coefficients have
  characteristic `p`, `q = p ^ n` and `χ ^ q = χ`.
* `TauCeti.apply_pow_char_of_trace`: `ψ (x ^ p) = ψ x` when `ψ` factors through the trace to
  `𝔽_p`.
* `MulChar.gaussSum_ringHomComp`: `g(f ∘ χ, f ∘ ψ) = f (g(χ, ψ))` for a ring homomorphism `f` of
  the coefficients.
* `TauCeti.map_gaussSum_of_compAddChar_eq_pow`: `σ (g(χ, ψ)) = χ'⁻¹ (c) g(χ', ψ)` if a ring
  endomorphism `σ` of the coefficients satisfies `σ ∘ χ = χ'` and `σ ∘ ψ = ψ ^ c`, and `c` is a
  unit.
* `MulChar.gaussSum_pow_eq_sum`: `g(χ, ψ) ^ k = ∑_{x : Fin k → R} χ (∏ xᵢ) ψ (∑ xᵢ)`.
* `MulChar.gaussSum_pow_char_left`: `g(χ ^ p, ψ) = g(χ, ψ)` when `ψ (x ^ p) = ψ x`.

* K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, Chapter 8, §2,
  Proposition 8.2.2, and Chapter 14, §5.
-/

public section

namespace TauCeti

variable {F : Type*} [Field F] [Fintype F]

section FiniteRing

variable {R : Type*} [CommRing R] [Fintype R]

/-- **The product of a Gauss sum and its conjugate sum is `#R`** whenever the shifted Gauss sums
are proportional to `χ⁻¹`. Let `ψ` be a primitive additive character of the finite ring `R`, and
suppose that `g(χ, x ↦ ψ (b * x)) = χ⁻¹ b * g(χ, ψ)` for every `b ∈ R`, nonunits included. Then
`g(χ, ψ) g(χ⁻¹, ψ⁻¹) = #R`. Over a finite field this is Mathlib's
`gaussSum_mul_gaussSum_eq_card`; over `ZMod n` the hypothesis holds for primitive Dirichlet
characters (`gaussSum_mulShift_of_isPrimitive`). -/
theorem gaussSum_mul_gaussSum_inv_eq_card_of_forall_mulShift {R' : Type*} [CommRing R']
    [IsDomain R'] {χ : MulChar R R'} {ψ : AddChar R R'}
    (hχ : ∀ b, gaussSum χ (ψ.mulShift b) = χ⁻¹ b * gaussSum χ ψ) (hψ : ψ.IsPrimitive) :
    gaussSum χ ψ * gaussSum χ⁻¹ ψ⁻¹ = Fintype.card R := by
  classical
  simp only [gaussSum]
  rw [Finset.mul_sum]
  calc
    ∑ b, gaussSum χ ψ * (χ⁻¹ b * ψ⁻¹ b) = ∑ b, gaussSum χ (ψ.mulShift b) * ψ⁻¹ b := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hχ b]
      ring
    _ = ∑ b, ∑ a, χ a * ψ (b * a) * ψ (-b) := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [gaussSum, AddChar.mulShift_apply, AddChar.inv_apply, Finset.sum_mul]
    _ = ∑ a, χ a * ∑ b, ψ (b * (a - 1)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [mul_assoc, ← ψ.map_add_eq_mul]
      congr 2
      ring
    _ = Fintype.card R := by
      simp_rw [AddChar.sum_mulShift _ hψ]
      rw [Finset.sum_eq_single 1]
      · simp
      · intro b _ hb
        simp [sub_eq_zero, hb]
      · simp

end FiniteRing

end TauCeti

namespace MulChar

variable {F : Type*} [Field F] [Fintype F]

end MulChar
