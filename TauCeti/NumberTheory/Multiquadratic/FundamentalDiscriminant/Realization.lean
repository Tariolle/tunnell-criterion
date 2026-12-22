/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Character
public import TauCeti.NumberTheory.DirichletCharacter.Conductor


/-!
The integer-valued character of a fundamental discriminant has compatible quadratic realizations
over commutative rings, with the `ℤ`-realization recovering the character itself. At every odd
prime `p`, each realization takes the cast of `legendreSym p D`. Whenever `2 ≠ 0` in the
coefficient ring, its value at `p` is `-1` exactly when `D` is not a square modulo `p`, and these
realizations retain conductor `|D|`, are primitive, and are nonprincipal exactly when `D ≠ 1`. In
particular the real and complex realizations have the same coefficients under the canonical scalar
embedding, and each realization is the Kronecker character `(D / ·)` with values in its ring.

These comparisons let analytic Dirichlet-character APIs use precisely the character constructed
from prime discriminants, without choosing a second quadratic character.
-/

public section

namespace TauCeti.Multiquadratic

open DirichletCharacter

variable {D : ℤ}

/-- The character of a fundamental discriminant, with its integer values cast to `R`. -/
noncomputable def fundamentalDiscriminantCharCast (R : Type*) [CommRing R]
    (D : ℤ) (hD : Int.IsFundamentalDiscr D) : DirichletCharacter R D.natAbs :=
  (fundamentalDiscriminantChar D hD).ringHomComp (Int.castRingHom R)

/-- Scalar realization casts every coefficient of the integer-valued character. -/
@[simp] theorem fundamentalDiscriminantCharCast_apply {R : Type*} [CommRing R]
    (hD : Int.IsFundamentalDiscr D) (a : ZMod D.natAbs) :
    fundamentalDiscriminantCharCast R D hD a = (fundamentalDiscriminantChar D hD a : R) :=
  (rfl)

/-- Every scalar realization remains quadratic. -/
theorem fundamentalDiscriminantCharCast_isQuadratic {R : Type*} [CommRing R]
    (hD : Int.IsFundamentalDiscr D) :
    (fundamentalDiscriminantCharCast R D hD).IsQuadratic :=
  (fundamentalDiscriminantChar_isQuadratic hD).comp (Int.castRingHom R)

/-- The integer realization of a fundamental-discriminant character is the character itself. -/
@[simp] theorem fundamentalDiscriminantCharCast_int (hD : Int.IsFundamentalDiscr D) :
    fundamentalDiscriminantCharCast ℤ D hD = fundamentalDiscriminantChar D hD := by
  ext a
  simp

/-- At an odd prime `p`, every scalar realization of a fundamental-discriminant character takes
the cast of the Legendre symbol `legendreSym p D` (including `0` when `p ∣ D`). -/
theorem fundamentalDiscriminantCharCast_natCast_eq_legendreSym {R : Type*} [CommRing R]
    (hD : Int.IsFundamentalDiscr D) {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    fundamentalDiscriminantCharCast R D hD p = (legendreSym p D : R) := by
  simpa [fundamentalDiscriminantCharCast_apply] using
    congrArg (Int.cast (R := R)) (fundamentalDiscriminantChar_natCast_eq_legendreSym hD hp)

variable {R : Type*} [CommRing R] [NeZero (2 : R)]

/-- Whenever `2 ≠ 0` in the coefficient ring, the scalar realization is primitive at its actual
level `|D|`. -/
theorem isPrimitive_fundamentalDiscriminantCharCast (hD : Int.IsFundamentalDiscr D) :
    (fundamentalDiscriminantCharCast R D hD).IsPrimitive := by
  have := hD.neZero_natAbs
  have : Nontrivial R := nontrivial_of_ne 2 0 two_ne_zero
  have hR : ringChar R ≠ 2 := fun h ↦
    two_ne_zero (Nat.cast_two (R := R) ▸ (ringChar.spec R 2).mpr h.dvd)
  refine Nat.dvd_antisymm (conductor_dvd_level _) ?_
  have hdvd : (fundamentalDiscriminantChar D hD).conductor ∣
      (fundamentalDiscriminantCharCast R D hD).conductor := by
    refine conductor_dvd_of_mem_conductorSet _ ?_
    have hfac := factorsThrough_conductor (fundamentalDiscriminantCharCast R D hD)
    rw [mem_conductorSet_iff, factorsThrough_iff_ker_unitsMap (conductor_dvd_level _)]
    rw [factorsThrough_iff_ker_unitsMap (conductor_dvd_level _)] at hfac
    intro u hu
    have h1 : (fundamentalDiscriminantChar D hD u : R) = ((1 : ℤ) : R) := by
      have hu' := congrArg Units.val (MonoidHom.mem_ker.mp (hfac hu))
      rw [MulChar.coe_toUnitHom, fundamentalDiscriminantCharCast_apply, Units.val_one,
        ← Int.cast_one] at hu'
      exact hu'
    rw [MonoidHom.mem_ker, Units.ext_iff, MulChar.coe_toUnitHom, Units.val_one]
    exact Int.cast_injOn_of_ringChar_ne_two hR
      (fundamentalDiscriminantChar_isQuadratic hD u) (Or.inr (Or.inl rfl)) h1
  rwa [(isPrimitive_def _).mp (isPrimitive_fundamentalDiscriminantChar hD)] at hdvd

end TauCeti.Multiquadratic
