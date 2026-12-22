
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.OrderOfElement
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeA.Basic
import TauTrack.Braiding.Semion
import TauCeti.LinearAlgebra.IntegralLattice.Milgram
import Backport.Patch.Mathlib.Algebra.MonoidAlgebra.Defs
import Backport.Patch.Mathlib.Algebra.Star.Module
import Backport.Patch.Mathlib.Algebra.Star.StarAlgHom
import Backport.Patch.Mathlib.Data.Matrix.Basic
import Backport.Patch.Mathlib.GroupTheory.Index
import Backport.Patch.Mathlib.LinearAlgebra.LinearIndependent.Basic
import Backport.Patch.Mathlib.RingTheory.Ideal.Maps
import Backport.Patch.Mathlib.SetTheory.Ordinal.Arithmetic


/-!
The **Gauss sum** of a braiding of graded modules is `∑_a R^{aa}`, the sum of its self-braidings
(`gaussSum`; `AbelianCocycle.gaussSum` for a braiding given by an abelian cocycle). It depends
only on the quadratic form, so it is a gauge invariant (`gaussSum_eq_of_gaugeEquiv`).

When the self-braiding is `e(q)` for a finite quadratic module, the Gauss sum is TauCeti's
Gauss sum of that module (`gaussSum_eq_gaussSum`). For the discriminant form of an even
nondegenerate lattice `L`, Milgram's formula (TauCeti's
`gaussSign_discriminantQuadraticModule_eq_sigPos_sub_sigNeg`) then gives
`√|A_L| · e((t₊ − t₋)/8)` (`gaussSum_eq_signature`). The phase of the braiding is the signature
of the lattice modulo 8: the central charge.

Two instances:

* `A₂`: the braiding of `a2_braiding` has Gauss sum `i√3`, central charge `2` (`a2_gaussSum`).
* `A₁`: the semion's self-braiding is `e(q)` for the `A₁` discriminant form (`semion_self`). Its
  Gauss sum is `1 + i = √2 · e(1/8)`, central charge `1` (`semion_gaussSum_eq_signature`). The
  semion lives over a nontrivial associator, so the `A₁` form is not a braiding over `F = 1`
  (`R_ne_of_sq_eq_neg_one`).

The signature of `Aₙ` modulo 8 is the Gauss-sum invariant of its discriminant form
(`typeA_gaussSign`).

* A. N. Milgram; see J. Milnor and D. Husemoller, *Symmetric bilinear forms*, Springer (1973),
  Appendix 4.
* A. Joyal and R. Street, *Braided tensor categories*, Adv. Math. 102 (1993).
-/

namespace TauTrack.Braiding

open TauCeti

section GaussSum

variable {K : Type*} [CommSemiring K] {A : Type*} [CommGroup A] [Fintype A] [DecidableEq A]

end GaussSum

section Module

variable (M : FiniteQuadraticModule) [Fintype M] [DecidableEq M]

end Module

section Lattice

open IntegralLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V] (L : IntegralLattice V) [L.IsNondegenerate]
  (hL : L.IsEven) [Fintype (L.discriminantQuadraticModule hL)]
  [DecidableEq (L.discriminantQuadraticModule hL)]

end Lattice

section TypeA

open IntegralLattice

/-- The Gauss-sum invariant of the `Aₙ` discriminant form is `n`, the signature of `Aₙ`
(Milgram, through TauCeti's isometry with the root lattice). -/
theorem typeA_gaussSign (n : ℕ) : (typeAStandardQuadraticModule n).gaussSign = n := by
  rw [FiniteQuadraticModule.Isometry.gaussSign_eq (typeADiscriminantQuadraticIsometry n),
    gaussSign_discriminantQuadraticModule_eq_sigPos_sub_sigNeg]
  have h := (isPosDef_typeARootLattice n).signature_eq
  simp only [signature, Prod.mk.injEq] at h
  rw [h.1, h.2.2, Module.finrank_eq_card_basis (typeASimpleRootBasis n)]
  simp

end TypeA

section Semion

variable {K : Type*} [CommSemiring K] {M : Type*} [CommMonoid M] [Fintype M] [DecidableEq M]

/-- **The Gauss sum of a braiding given by an abelian cocycle** `(ω, c)`: `∑_a c(a, a)`. -/
def AbelianCocycle.gaussSum {ω : Cocycle3 M K} (c : AbelianCocycle ω) : K := ∑ a, (c.c a a : K)

open IntegralLattice

/-- **The semion is the `A₁` discriminant form.** Its self-braiding is `e(q)` for TauCeti's cyclic
model of the `A₁` discriminant form, `q(1) = 1/4`. -/
theorem semion_self (a : Multiplicative (ZMod 2)) :
    (((twoBraiding unitI unitI_pow_four).c a a : ℂˣ) : ℂ) =
      expCircle ((typeAStandardQuadraticModule 1).quadratic a.toAdd) := by
  obtain ⟨x, rfl⟩ : ∃ x : ZMod 2, Multiplicative.ofAdd x = a := ⟨a.toAdd, rfl⟩
  rw [toAdd_ofAdd]
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) x with rfl | rfl
  · have h0 : (typeAStandardQuadraticModule 1).quadratic 0 = 0 := QuadraticMap.map_zero _
    simp only [twoBraiding, ex, toAdd_ofAdd, show ZMod.val (0 : ZMod 2) = 0 from rfl, mul_zero,
      pow_zero, Units.val_one]
    rw [show (0 : ZMod 2) = (0 : (typeAStandardQuadraticModule 1).carrier) from rfl, h0,
      AddChar.map_zero_eq_one]
  · have h4 : (((1 : ℕ) : ℚ) / (2 * (((1 : ℕ) : ℚ) + 1))) = 1 / 4 := by norm_num
    rw [typeAStandardQuadraticModule_quadratic_one, h4, expCircle_one_div_four]
    simp [twoBraiding, ex, unitI, show ZMod.val (1 : ZMod 2) = 1 from rfl]

/-- **The semion's Gauss sum is the Gauss sum of the `A₁` discriminant form.** -/
theorem semion_gaussSum :
    (twoBraiding unitI unitI_pow_four).gaussSum = (typeAStandardQuadraticModule 1).gaussSum := by
  rw [AbelianCocycle.gaussSum, FiniteQuadraticModule.gaussSum, ← finsum_eq_sum_of_fintype]
  exact finsum_eq_of_bijective Multiplicative.toAdd Multiplicative.toAdd.bijective semion_self

/-- The semion's Gauss sum is `1 + i`. -/
theorem semion_gaussSum_eq : (twoBraiding unitI unitI_pow_four).gaussSum = 1 + Complex.I := by
  rw [AbelianCocycle.gaussSum, ← Equiv.sum_comp Multiplicative.ofAdd]
  show ∑ x : Fin 2, _ = _
  rw [Fin.sum_univ_two]
  simp only [twoBraiding, ex, unitI, Units.val_pow_eq_pow_val, Units.val_mk0]
  change Complex.I ^ (0 * 0) + Complex.I ^ (1 * 1) = 1 + Complex.I
  simp

/-- **The semion has central charge `1`** (Milgram for `A₁`): its Gauss sum is `√2 · e(1/8)`. -/
theorem semion_gaussSum_eq_signature :
    (twoBraiding unitI unitI_pow_four).gaussSum = √2 * expCircle (ZMod.toRatAddCircle 8 1) := by
  rw [semion_gaussSum, (isNondegenerate_typeAStandardQuadraticModule 1).gaussSum_eq,
    typeA_gaussSign]
  have hc : Nat.card (typeAStandardQuadraticModule 1).carrier = 2 := Nat.card_zmod 2
  rw [hc]
  push_cast
  rfl

end Semion

end TauTrack.Braiding
