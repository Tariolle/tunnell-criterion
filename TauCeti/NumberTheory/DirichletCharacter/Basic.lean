/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
import TauCeti.Data.ZMod.Units
import TauCeti.NumberTheory.MulChar.Basic
public import Backport.Patch.Mathlib.NumberTheory.DirichletCharacter.Basic


/-!
A nonprincipal character has sum zero over a full period of natural-number representatives.

Facts about when a Dirichlet character `χ` mod `N` factors through a divisor of `N`, stated for
characters valued in any `CommMonoidWithZero`, which is the generality of
`DirichletCharacter.factorsThrough_iff_ker_unitsMap` and of the conductor.

If `χ` does not factor through `d ∣ N`, then knowing a unit's reduction modulo `d` does not
determine its character value: every unit has a partner in the same fibre of `ZMod.unitsMap` on
which `χ` takes a different value. This is the form the level-lowering argument for the
conductor theorem consumes.

If the lift of `χ` to a multiple level factors through `d`, then `χ` itself factors through
`gcd (N, d)`: `changeLevel` preserves the conductor, which then divides both. This is how a
factorisation found at an auxiliary level is brought back to the level of `χ`; the arithmetic
case the descent uses is `d = L N / p` with `p ∣ N` coprime to `L`, where the gcd is `N / p`.

* `DirichletCharacter.sum_range_eq_zero_of_ne_one`: cancellation over a full period.
* `DirichletCharacter.three_le_level_of_ne_one`: any nonprincipal character at a nonzero level has
  level at least `3`.
* `DirichletCharacter.exists_alt_unit_in_coset_with_char_separation`: character separation within
  a fibre of the reduction map.
* `DirichletCharacter.sum_mul_apply_sub_eq_zero_of_isPrimitive`: if `χ ψ` is primitive, then the
  convolution `∑_x χ(x) ψ(t - x)` vanishes at every nonunit `t`.
* `DirichletCharacter.factorsThrough_gcd_of_changeLevel_factorsThrough`: a factorisation of the
  lift to a multiple level through `d` descends to a factorisation of `χ` through `gcd (N, d)`,
  and `DirichletCharacter.factorsThrough_div_of_changeLevel_factorsThrough`: its arithmetic
  specialisation, from `L N / p` to `N / p`.
* `DirichletCharacter.factorsThrough_div_iff_factorization_conductor_lt`: for a prime `p ∣ N`,
  `χ` factors through `N / p` exactly when `v_p(cond χ) < v_p(N)`.
* `DirichletCharacter.exists_eq_comp_unitsMap_of_factorsThrough`: a factorisation of
  `MulChar.ofUnitHom χ` through `d`, read back on unit homomorphisms as `χ = χ₀ ∘ unitsMap`.
* `DirichletCharacter.changeLevel_primitiveCharacter_toUnitHom_comp_unitsMap`,
  `DirichletCharacter.eq_changeLevel_primitiveCharacter_toUnitHom_of_comp_unitsMap_eq`,
  `DirichletCharacter.conductor_dvd_and_eq_changeLevel_primitiveCharacter_toUnitHom`:
  a unit homomorphism modulo `M ∣ N` pulling back to `χ` modulo `N` is uniquely the raise of the
  primitive character of `χ` to level `M`, together with the trivial-character specialisations
  `DirichletCharacter.conductor_ofUnitHom_one` and
  `DirichletCharacter.changeLevel_primitiveCharacter_ofUnitHom_one_toUnitHom`.
* `DirichletCharacter.factorsThroughEquiv`: the characters at level `N` factoring through
  `d ∣ N` correspond to the characters modulo `d`.
* `DirichletCharacter.changeLevel_apply_unitsMap`: evaluate a lifted character at a unit by
  reducing the unit to the original level.
* `DirichletCharacter.changeLevel_ringHomComp`: raising the level commutes with a change of
  coefficient ring.
* `DirichletCharacter.changeLevel_natCast_of_coprime`: changing the level preserves the values
  at naturals prime to the new level, and
  `DirichletCharacter.changeLevel_ringHomComp_intCast_apply`: the value of a lifted integer-valued
  character at an integer prime to the new level.
* `DirichletCharacter.changeLevel_natCast`: the raised character is `χ` at the naturals prime to
  the new level and `0` at the others, and
  `DirichletCharacter.changeLevel_natCast_eq_ite_coprime_div`: the same with the coprimality to
  `n / d` in place of `n`, and `DirichletCharacter.changeLevel_mul_prime_natCast`: raising the
  level by a prime `p` kills the values at the multiples of `p` and keeps the others.
* `DirichletCharacter.apply_intCast_eq_of_forall_isCoprime`: characters of equal levels agreeing
  at the integers prime to the level agree at every integer.
* `DirichletCharacter.eq_changeLevel_iff_forall_isCoprime`,
  `DirichletCharacter.forall_isCoprime_changeLevel_apply_eq_iff`: a character modulo `N` is the
  lift of a character modulo `d ∣ N` iff they agree at integers prime to `N`, and agreement on
  coprime integers is invariant under lifting `N` to a nonzero multiple `M`.
* `DirichletCharacter.one_natCast`: the trivial character modulo `N` is `1` at the natural numbers
  prime to `N` and `0` at the others.
* `DirichletCharacter.apply_eq_one_of_conductor_dvd`: a character is `1` at every integer prime
  to its level and congruent to `1` modulo a multiple of its conductor.
* `DirichletCharacter.primitiveCharacter_pow_eq_one`: at a nonzero level, the primitive character
  of a character of order dividing `n` has order dividing `n`.
* `DirichletCharacter.conductor_dvd_iff_forall_odd`: conversely, the conductor divides `d`, which
  need not divide the level, as soon as the character is `1` at every *odd* natural number prime
  to the level and congruent to `1` modulo `d`. This is how a divisibility of the conductor is
  read off the values of the Kronecker symbol at odd arguments.
* `DirichletCharacter.changeLevel_mul`: raising the levels of the factors raises their common-level
  product; `DirichletCharacter.changeLevel_trans_mul_toUnitHom` reads raising a product through an
  intermediate level on unit homomorphisms.
* `DirichletCharacter.mul_apply_neg_one`: the common-level product multiplies the values at `-1`.
* `DirichletCharacter.changeLevel_apply_neg_one`,
  `DirichletCharacter.primitiveCharacter_apply_neg_one`, `DirichletCharacter.even_changeLevel_iff`,
  `DirichletCharacter.conductor_ite_changeLevel`: changing the level and passing to the primitive
  character preserve the value at `-1`, hence parity and the signed conductor.
* `DirichletCharacter.conductor_eq_prime_pow_of_emod_eq_of_apply_ne_apply`: a primitivity
  criterion at a prime-power level, obtained by comparing values on congruent units, and its
  specialisations `DirichletCharacter.conductor_eq_four_of_apply_one_ne_apply_three` and
  `DirichletCharacter.conductor_eq_eight_of_apply_one_ne_apply_five`.
* `DirichletCharacter.ext_of_level_four`, `DirichletCharacter.ext_of_level_eight`: a character of
  level four is determined by its value at `3`, and one of level eight by its values at `3`
  and `5`.
* `DirichletCharacter.sq_eq_one_of_level_eight`, `DirichletCharacter.inv_eq_self_of_level_eight`:
  every unit modulo eight squares to one, so every character of level eight has order dividing two
  and is its own inverse.
* `DirichletCharacter.subsingleton_of_le_two`: at the levels `1` and `2` there is only one
  character.
* `DirichletCharacter.sum_mul_eq_zero_of_forall_units`: coefficient extraction by orthogonality; a
  combination of symmetrised character sums that vanishes on every pair of units has vanishing
  coefficients against every pair of character multiplicities.
* `DirichletCharacter.ne_one_of_mul_eq_one_right`: if `χ ≠ 1` and `χ.mul ψ = 1` for `ψ` of nonzero
  level, then `ψ ≠ 1`.
* `DirichletCharacter.changeLevel_ofUnitHom_pow_eq_one_iff`: a power of the zero extension of a
  unit homomorphism `χ`, raised to a nonzero level, is trivial exactly when that power of `χ` is.

Adapted from the AINTLIB `LeanModularForms` project (Chris Birkbeck,
`github.com/CBirkbeck/AINTLIB`, Apache-2.0) at commit `2baa76f74`, file
`projects/LeanModularForms/LeanModularForms/Eigenforms/ConductorTheorem.lean`, declaration
`exists_alt_unit_in_coset_with_char_separation` (:656). The source reaches it through an
intermediate shift form (`exists_kernel_unit_with_char_shift`, :646) and a separate
non-factorisation witness (`exists_unit_of_not_factorsThrough`, :542); each is a one-line
consequence of the other, so only this form is ported and the extraction is done inline.

`factorsThrough_div_of_changeLevel_factorsThrough` is extracted from the same project at commit
`eb9621e7bcb0ce220ad53983ec45d987cb5b9002`, file
`projects/LeanModularForms/LeanModularForms/StrongMultiplicityOne/InductiveStep.lean`: the
conductor step inside the proof of `miyake_4_6_8_factor_dichotomy`, which the source carries as
the private lemmas `conductor_dvd_of_factorsThrough`, `factorsThrough_of_conductor_dvd` and
`conductor_changeLevel` specialised to `L N / p`. Here those three are Mathlib's
`conductor_dvd_of_mem_conductorSet`, `mem_conductorSet_iff_conductor_dvd` and
`conductor_changeLevel`, so what is ported is the arithmetic of the descent — the conductor
divides `gcd (N, L N / p) = N / p` — stated once for characters valued in any
`CommMonoidWithZero`.
-/

public section

namespace DirichletCharacter

/-- On a unit, a Dirichlet character lifted to a multiple level takes its value at the reduction
of that unit to the original level. -/
theorem changeLevel_apply_unitsMap {R : Type*} [CommMonoidWithZero R] {M N : ℕ}
    (χ : DirichletCharacter R M) (hMN : M ∣ N) (a : (ZMod N)ˣ) :
    changeLevel hMN χ a = χ (ZMod.unitsMap hMN a) := by
  rw [changeLevel_eq_cast_of_dvd, ZMod.unitsMap_val]

/-- A character which factors through `d` takes the same value on level-units congruent modulo
`d`. -/
theorem apply_eq_apply_of_factorsThrough {R : Type*} [CommMonoidWithZero R] {N d : ℕ}
    (chi : DirichletCharacter R N) (hfac : chi.FactorsThrough d) {a b : ℤ}
    (ha : IsCoprime a N) (hb : IsCoprime b N) (hab : a % d = b % d) :
    chi a = chi b := by
  obtain ⟨hd, psi, rfl⟩ := hfac
  rw [changeLevel_eq_cast_of_dvd' psi hd ha, changeLevel_eq_cast_of_dvd' psi hd hb]
  exact congrArg psi ((ZMod.intCast_eq_intCast_iff' a b d).2 hab)

/-- **A primitivity criterion at a prime-power level.** A character of level `p ^ k` taking
different values on two level-units congruent modulo `p ^ (k - 1)` cannot factor through a proper
divisor of its level, so its conductor is the full level `p ^ k`. -/
theorem conductor_eq_prime_pow_of_emod_eq_of_apply_ne_apply {R : Type*} [CommMonoidWithZero R]
    {p k : ℕ} (hp : p.Prime) (chi : DirichletCharacter R (p ^ k)) {a b : ℤ}
    (ha : IsCoprime a (p ^ k : ℕ)) (hb : IsCoprime b (p ^ k : ℕ))
    (hab : a % (p ^ (k - 1) : ℕ) = b % (p ^ (k - 1) : ℕ)) (hdist : chi a ≠ chi b) :
    chi.conductor = p ^ k := by
  obtain ⟨j, hjk, hc⟩ := (Nat.dvd_prime_pow hp).mp chi.conductor_dvd_level
  rcases hjk.lt_or_eq with hlt | rfl
  · -- A smaller conductor divides `p ^ (k - 1)`, so `a` and `b` are congruent modulo it.
    have hdvd : chi.conductor ∣ p ^ (k - 1) := hc ▸ pow_dvd_pow p (by omega)
    exact absurd (apply_eq_apply_of_factorsThrough _ (factorsThrough_conductor chi) ha hb
      (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hdvd) hab)) hdist
  · exact hc

/-- A character of level four which distinguishes `1` and `3` is primitive. -/
theorem conductor_eq_four_of_apply_one_ne_apply_three {R : Type*} [CommMonoidWithZero R]
    (chi : DirichletCharacter R 4) (hdist : chi (1 : ℤ) ≠ chi (3 : ℤ)) :
    chi.conductor = 4 :=
  conductor_eq_prime_pow_of_emod_eq_of_apply_ne_apply (p := 2) (k := 2) Nat.prime_two chi
    isCoprime_one_left ⟨-1, 1, by norm_num⟩ (by norm_num) hdist

/-- A character of level eight which distinguishes `1` and `5` is primitive. -/
theorem conductor_eq_eight_of_apply_one_ne_apply_five {R : Type*} [CommMonoidWithZero R]
    (chi : DirichletCharacter R 8) (hdist : chi (1 : ℤ) ≠ chi (5 : ℤ)) :
    chi.conductor = 8 :=
  conductor_eq_prime_pow_of_emod_eq_of_apply_ne_apply (p := 2) (k := 3) Nat.prime_two chi
    isCoprime_one_left ⟨5, -3, by norm_num⟩ (by norm_num) hdist

/-- Raising the level of a Dirichlet character does not change its value at a natural number
prime to the new level. -/
theorem changeLevel_natCast_of_coprime {R : Type*} [CommMonoidWithZero R] {d n : ℕ} (h : d ∣ n)
    (χ : DirichletCharacter R d) {m : ℕ} (hm : m.Coprime n) : changeLevel h χ m = χ m := by
  simpa using changeLevel_eq_cast_of_dvd' χ h (a := (m : ℤ)) (Nat.isCoprime_iff_coprime.mpr hm)

/-- **A character is trivial modulo a multiple of its conductor.** If the conductor of `χ`
divides `d`, then `χ a = 1` for every integer `a` prime to the level with `a ≡ 1 (mod d)`. The
divisor `d` need not divide the level. -/
theorem apply_eq_one_of_conductor_dvd {R : Type*} [CommMonoidWithZero R] {N d : ℕ}
    (χ : DirichletCharacter R N) (hd : χ.conductor ∣ d) {a : ℤ} (ha : IsCoprime a N)
    (had : a ≡ 1 [ZMOD d]) : χ a = 1 := by
  rw [← primitiveCharacter_apply_of_isCoprime χ ha,
    (ZMod.intCast_eq_intCast_iff _ _ _).mpr (had.of_dvd (Int.natCast_dvd_natCast.mpr hd)),
    Int.cast_one, map_one]

/-- **The conductor, read on odd representatives.** The conductor of `χ` divides `d` exactly
when `χ a = 1` for every odd natural number `a` prime to the level `N` with `a ≡ 1 (mod d)`.
The divisor `d` need not divide `N`. Testing only odd `a` is what makes the criterion usable for
the Kronecker symbol, which agrees with the Jacobi symbol only at odd arguments. -/
theorem conductor_dvd_iff_forall_odd {R : Type*} [CommMonoidWithZero R] {N : ℕ} [NeZero N]
    (χ : DirichletCharacter R N) {d : ℕ} :
    χ.conductor ∣ d ↔ ∀ a : ℕ, _root_.Odd a → a.Coprime N → a ≡ 1 [MOD d] → χ a = 1 := by
  refine ⟨fun hd a _ haN had ↦ ?_, fun h ↦ ?_⟩
  · simpa using χ.apply_eq_one_of_conductor_dvd hd (Nat.isCoprime_iff_coprime.mpr haN)
      (Int.natCast_modEq_iff.mpr had)
  rcases eq_or_ne d 0 with rfl | hd
  · exact dvd_zero _
  -- The factorisation through `d` is found at the level `N * d`, where every unit congruent to
  -- `1` modulo `d` is the class of an odd natural number; it descends to `χ` because
  -- `changeLevel` preserves the conductor.
  have : NeZero (N * d) := ⟨mul_ne_zero (NeZero.ne N) hd⟩
  have hfac : (changeLevel (dvd_mul_right N d) χ).FactorsThrough d := by
    refine (factorsThrough_iff_ker_unitsMap (dvd_mul_left d N)).mpr fun u hu ↦ ?_
    obtain ⟨a, ha, hao, rfl⟩ := ZMod.exists_odd_unitOfCoprime_eq u
    have had : a ≡ 1 [MOD d] := by
      simpa [Units.ext_iff, ← ZMod.natCast_eq_natCast_iff] using hu
    simpa [Units.ext_iff, changeLevel_natCast_of_coprime _ _ ha] using
      h a hao (ha.coprime_dvd_right (dvd_mul_right N d)) had
  simpa [conductor_changeLevel] using conductor_dvd_of_mem_conductorSet _ hfac

/-- **Raising a product through an intermediate level.** If `a ∣ m`, `b ∣ m` and `m ∣ n`, the
product of `χ₁` and `χ₂` raised directly to level `n` is, on units, their product raised to
level `m` composed with the reduction `(ZMod n)ˣ → (ZMod m)ˣ`. -/
theorem changeLevel_trans_mul_toUnitHom {R : Type*} [CommMonoidWithZero R] {a b m n : ℕ}
    (χ₁ : DirichletCharacter R a) (χ₂ : DirichletCharacter R b) (h₁ : a ∣ m) (h₂ : b ∣ m)
    (h : m ∣ n) :
    (changeLevel (h₁.trans h) χ₁ * changeLevel (h₂.trans h) χ₂).toUnitHom =
      (changeLevel h₁ χ₁ * changeLevel h₂ χ₂).toUnitHom.comp (ZMod.unitsMap h) := by
  rw [changeLevel_trans χ₁ h₁ h, changeLevel_trans χ₂ h₂ h, ← map_mul, changeLevel_toUnitHom]

/-- Raising the level of a Dirichlet character does not change its value at `-1`. -/
@[simp]
theorem changeLevel_apply_neg_one {R : Type*} [CommMonoidWithZero R] {d n : ℕ} (h : d ∣ n)
    (χ : DirichletCharacter R d) : changeLevel h χ (-1) = χ (-1) := by
  simpa using changeLevel_eq_cast_of_dvd' χ h (a := -1) (IsCoprime.neg_left isCoprime_one_left)

end DirichletCharacter
