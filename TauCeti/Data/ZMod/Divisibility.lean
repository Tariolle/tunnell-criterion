/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck, The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.Data.ZMod.Units
public import Mathlib.Data.ZMod.QuotientRing
public import Backport.Patch.Mathlib.Algebra.MonoidAlgebra.Defs
public import Backport.Patch.Mathlib.Algebra.Star.Module
public import Backport.Patch.Mathlib.Algebra.Star.StarAlgHom
public import Backport.Patch.Mathlib.Data.Matrix.Basic
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Backport.Patch.Mathlib.RingTheory.Ideal.Quotient.Operations
public import Backport.Patch.Mathlib.RingTheory.Int.Basic


/-!
Facts about integers read off congruences in `ZMod n`, and divisibility inside the ring `ZMod n`
itself.

A linear congruence with unit coefficient is solvable: if `b` is a unit modulo `n`, then some
residue `j : ZMod n` satisfies `n ∣ a - j.val * b` over `ℤ`. The solution is `j = a b⁻¹`, and it
is returned as a residue class together with its canonical representative `j.val`, which is the
form a coset representative indexed by `Fin n` needs.

`ZMod.exists_dvd_sub_val_mul` was extracted from
`TauCeti/NumberTheory/ModularForms/CongruenceSubgroups.lean`, where it was private; that index
calculation was ported from the AINTLIB `LeanModularForms` project
(`LeanModularForms/HeckeRIngs/GL2/CongruenceIndex.lean`, Chris Birkbeck, Apache-2.0). The lemma is
consumed there and in `HeckeRing/GL2/Gamma1/CoprimeCosets.lean`.

`ZMod.natCast_dvd_val_sub_of_unitsMap_eq` is adapted from the same project (Chris Birkbeck,
`github.com/CBirkbeck/AINTLIB`, Apache-2.0) at commit `2baa76f74`, file
`projects/LeanModularForms/LeanModularForms/Eigenforms/ConductorTheorem.lean`, declaration
`natCast_val_sub_dvd_of_unitsMap_eq` (:665). Three departures from the source: it is stated for an
arbitrary divisor `d ∣ N` rather than only for the reduction modulo `N / l`, which is all its
proof uses, it drops the source's nonzero-modulus hypothesis `[NeZero N]` (so it covers `N = 0`),
and the name places the divisibility in Mathlib's operand order.

* `ZMod.unitsEquivPi`: the Chinese remainder isomorphism for units,
  `(ℤ/n)ˣ ≃* Π p ∣ n, (ℤ/p ^ v_p(n))ˣ`.

* `ZMod.natCast_eq_neg_of_dvd_add`: if `n ∣ b + b'`, then `b' = -b` in `ZMod n`.
* `ZMod.natCast_val_div_eq_intCast_div`: division of a residue representative agrees with
  division of the original integer modulo the corresponding divisor of the residue modulus.
* `ZMod.exists_dvd_sub_val_mul`: the congruence `j b ≡ a (mod n)` has a solution `j : ZMod n`
  whenever `b` is a unit modulo `n`.
* `ZMod.natCast_dvd_val_sub_of_unitsMap_eq`: two units with the same image under `ZMod.unitsMap`
  along `d ∣ N` have `ZMod.val`s congruent modulo `d`, as integers.
* `ZMod.intCast_lcm_eq_of_eq_of_eq`: one residue modulo `lcm a b` from the residues modulo `a`
  and `b` — the Chinese remainder theorem for a single integer.
* `ZMod.natCast_natAbs_eq_of_mul_nonneg`: congruent integers with nonnegative product have
  congruent absolute values.
* `ZMod.eq_of_forall_cast_eq_of_prime_pow_dvd`: a residue modulo `n` is determined by its
  reductions modulo the prime powers dividing `n`.
* `ZMod.units_eq_of_forall_unitsMap_eq_of_prime_pow_dvd`: the same for units, through
  `ZMod.unitsMap`.
* `ZMod.equivPi_apply`: the components of Mathlib's Chinese remainder isomorphism `ZMod.equivPi`
  are the reductions modulo the prime powers exactly dividing `n`.
* `ZMod.unitsEquivPi_apply`, `ZMod.unitsMap_unitsEquivPi_symm`: the same for `ZMod.unitsEquivPi`.
* `ZMod.dvd_of_forall_mul_eq_zero`: divisibility inside `ZMod n` from annihilators: if every `r`
  with `r d = 0` has `r x = 0`, then `d ∣ x`.
-/

public section

namespace ZMod

/-- If `n ∣ b + b'`, then `b' = -b` in `ZMod n`. -/
theorem natCast_eq_neg_of_dvd_add {n b b' : ℕ} (h : n ∣ b + b') : (b' : ZMod n) = -b := by
  rw [eq_neg_iff_add_eq_zero, add_comm, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
  exact h

/-- Dividing a residue representative by `d` agrees modulo `m` with dividing the original
integer, when `m * d` divides the residue modulus. -/
theorem natCast_val_div_eq_intCast_div {N m d : ℕ} [NeZero N] (hmd : m * d ∣ N) (x : ℤ) :
    (((x : ZMod N).val / d : ℕ) : ZMod m) = ((x / d : ℤ) : ZMod m) := by
  have hd0 : (d : ℤ) ≠ 0 := by
    intro hzero
    have hd0 : d = 0 := by exact_mod_cast hzero
    exact NeZero.ne N (by simpa [hd0] using hmd)
  have hmd' : (m : ℤ) * d ∣ N := by exact_mod_cast hmd
  obtain ⟨k, hk⟩ : (m : ℤ) * d ∣ ((x : ZMod N).val : ℤ) - x :=
    hmd'.trans ((intCast_eq_intCast_iff_dvd_sub _ _ _).mp (by simp))
  have hval : ((x : ZMod N).val : ℤ) = x + d * (m * k) := by linarith
  rw [← Int.cast_natCast, Int.natCast_div, hval, Int.add_mul_ediv_left _ _ hd0,
    intCast_eq_intCast_iff_dvd_sub]
  exact ⟨-k, by ring⟩

/-- **A linear congruence with unit coefficient is solvable.** If `b` is a unit modulo `n`, then
`n ∣ a - j.val * b` for some `j : ZMod n`, namely `j = a b⁻¹`. -/
lemma exists_dvd_sub_val_mul (n : ℕ) [NeZero n] (a b : ℤ)
    (hb : IsUnit ((b : ℤ) : ZMod n)) : ∃ j : ZMod n, (n : ℤ) ∣ a - (j.val : ℤ) * b := by
  obtain ⟨u, hu⟩ := hb
  refine ⟨(a : ZMod n) * ↑u⁻¹, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val, mul_assoc]
  -- the coerced product collapses: `↑b = ↑u` by `hu`, and `u⁻¹ * u = 1` in the units
  have hunit : (↑u⁻¹ * ((b : ℤ) : ZMod n) : ZMod n) = 1 := by rw [← hu, Units.inv_mul]
  rw [hunit, mul_one, sub_self]

end ZMod
