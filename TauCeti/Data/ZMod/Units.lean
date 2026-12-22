/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck, Claude, Wentao Li
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Units
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Nat.GCD.Basic
import TauCeti.Data.ZMod.MulCastHom
public import Backport.Patch.Mathlib.Data.EReal.Basic
public import Backport.Patch.Mathlib.FieldTheory.IntermediateField.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.RingTheory.Int.Basic
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Backport.Patch.Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Backport.Patch.Mathlib.Topology.UniformSpace.Equiv


/-!
Results connecting unit and coprimality data over `ZMod d`, independent of one another:

* `Int.isUnit_intCast_iff_gcd_eq_one` — an integer is a *unit* mod `d` exactly when it is
  coprime to `d`. Its consumers are the Atkin-Lehner and bad-prime double-coset arguments in
  `TauCeti/NumberTheory/HeckeRing/GL2/Gamma0/`, which need the `Int.gcd` form of the unit
  condition carried by membership of `Δ₀(N)`, and `Int.exists_nonneg_lt_and_dvd_mul_sub` in
  `TauCeti/Data/Int/LinearCongruence.lean`, which needs the other direction.
* `ZMod.isUnit_intCast_natAbs_iff_isCoprime`: an integer is a unit modulo the absolute
  value of an integer exactly when those integers are coprime.
* `ZMod.isCoprime_of_intCast_eq_unit` — an integer lifting a unit of `ZMod d` is coprime to `d`.
  Its consumer is the comparison of the lens space region system with the straight genus-one
  diagram in `TauCeti/LowDimTopology/Heegaard/LensSpace/StraightDiagram.lean`.
* `ZMod.isUnit_intCast_two_pow_of_odd` — an odd integer is a unit modulo every power
  of two, including the trivial modulus at exponent zero.
* `ZMod.natAbs_cast` — the absolute value of the integer cast of a residue is its `ZMod.val`, at
  every level including `0`; its consumer is the Eisenstein series lifting lemma
  `TauCeti.EisensteinSeries.nonempty_gammaSet_iff_coprime_val`.
* `IsCoprime.exists_int_lifts` — a *pair* of coprime residues mod `d` lifts to a coprime pair
  of integers. Ported from the AINTLIB `LeanModularForms` project
  (`LeanModularForms/HeckeRIngs/GLn/SL2Surjection.lean`, Chris Birkbeck); its consumers include
  `TauCeti.gamma1CuspLabel_surjective` in
  `TauCeti/NumberTheory/ModularForms/CongruenceSubgroups/Cusp/Gamma1.lean`, and
  `TauCeti.EisensteinSeries.nonempty_gammaSet_intCast_iff` in
  `TauCeti/NumberTheory/ModularForms/EisensteinSeries/GammaSet.lean`.
* `ZMod.comp_unitsMap_eq_comp_unitsMap_of_comp_mul_left` — a lowered unit homomorphism
  stays lowered after restricting to a multiple of its modulus.
* `ZMod.exists_unitOfCoprime_eq` — every unit of `ZMod d` is `ZMod.unitOfCoprime` of a natural
  number coprime to `d`, so a statement about all units may be checked on those, and
  `ZMod.exists_odd_unitOfCoprime_eq` refines it to an odd such number. The odd form is what a
  statement about the Kronecker symbol, which agrees with the Jacobi symbol only at odd
  arguments, needs: its consumer is `DirichletCharacter.conductor_dvd_iff_forall_odd`.
* `ZMod.exists_isCoprime_mul_intCast_eq` — a unit modulo `d` lifts to an integer coprime to
  `n d`, for every `n ≠ 0`. Its consumers move a diamond label across `diag(1, n)` in
  `TauCeti/NumberTheory/HeckeRing/GL2/Gamma1/CoprimeCosets.lean` and
  `TauCeti/NumberTheory/HeckeRing/GL2/Gamma1/CoprimeMul.lean`.
* `IsCoprime.exists_isCoprime_sub_mul` — if the integers `a` and `c` are coprime, some translate
  `a - i c` is coprime to a prescribed integer `l ≠ 0`; it is
  `ZMod.exists_isCoprime_mul_intCast_eq` at the modulus `|l|`, read at the class of `a` modulo
  `|c|`. Its consumer is the `T`-factorisation of `Γ₀(N / l)`,
  `TauCeti.exists_eq_T_zpow_mul_conjScale_mul_T_zpow`, in
  `TauCeti/NumberTheory/ModularForms/Degeneracy.lean`. The statement is `exists_shift_isCoprime`
  (:430) of the AINTLIB `LeanModularForms` project
  (`LeanModularForms/HeckeRIngs/GL2/LevelRaise.lean`, Chris Birkbeck, Apache-2.0,
  <https://github.com/CBirkbeck/AINTLIB> @ `2baa76f742bdb4fb8ee323fabba41203bd390e08`); the source
  proves it through a product of primes of `l` (`primeProductCoprime` and two supports), which is
  not ported.
* `ZMod.unitOfCoprime_mul` — `ZMod.unitOfCoprime` is multiplicative in its numerator.
* `ZMod.val_mul_unitOfCoprime` — the least nonnegative representative of `c b` is `b c₀ mod d`
  for a unit `c` and the class of `b`. Its consumer is the positive smoothing of the Stickelberger
  element in `TauCeti/NumberTheory/Cyclotomic/Stickelberger/Smoothing.lean`.
* `ZMod.unitsMap_unitOfCoprime` — `ZMod.unitsMap` sends the class of `a` modulo `n` to the
  class of `a` modulo a divisor of `n`.
* `ZMod.unitsMap_neg` — `ZMod.unitsMap` commutes with negation. Its consumer is the signed
  Frobenius criterion in `TauCeti/NumberTheory/NumberField/Cyclotomic/RealSubfield.lean`.
* `ZMod.unitOfCoprime_mem_ker_unitsMap_iff` — the class of `a` prime to `n` lies in the kernel
  of `ZMod.unitsMap` to a divisor `m` of `n` exactly when `a ≡ 1 (mod m)`. Its consumer is the
  group form of the Jacobi symbol on the class of `1` in
  `TauCeti/NumberTheory/LegendreSymbol/JacobiSymbol/ClassOfOne.lean`.
* `ZMod.eq_comp_unitsMap_of_comp_unitsMap_eq` — a unit homomorphism that agrees with a lowered
  one after restriction along `ZMod.unitsMap` is itself that lowered one, read at the smaller
  modulus. Its consumers are the descent arguments of
  `TauCeti/NumberTheory/ModularForms/Newforms/Descent/`, which carry a nebentypus lowered modulo
  `M / p` along a chain of divisibilities.
* `ZMod.unitsMap_eq_inv_unitOfCoprime_of_intCast_mul_eq` and `ZMod.unitsMap_eq_one_of_intCast_eq` —
  a unit that is the class of an integer `c` with `c n ≡ 1`, respectively `c ≡ 1`, modulo a divisor
  `Q` of the modulus reduces to `ZMod.unitOfCoprime n` inverted, respectively to `1`, modulo `Q`.
  Their consumer is the diamond label of the Atkin-Lehner matrices in
  `TauCeti/NumberTheory/ModularForms/AtkinLehner/Hecke.lean`.
* `ZMod.unit_mul_eq_self_of_mem_ker_unitsMap` — a unit that reduces to `1` modulo
  `N / gcd(t, N)` fixes `t`. Its consumer is the vanishing of the Dirichlet convolution at a
  nonunit in `TauCeti/NumberTheory/DirichletCharacter/Basic.lean`.
* `ZMod.zmultiples_coe_unit_eq_top` — a unit of `ZMod d` generates `ZMod d` additively, so that
  translation by it is a single cycle; its consumer is the genus-one Heegaard diagram of a lens
  space in `TauCeti/LowDimTopology/Heegaard/LensSpace/Diagram.lean`.
* `ZMod.eq_of_cast_eq_of_coprime` — the uniqueness half of the Chinese remainder theorem: two
  residues modulo `a * b`, with `a` and `b` coprime, that agree modulo `a` and modulo `b` are
  equal. Its consumer is the cyclotomic normalization of the local Artin map in
  `TauCeti/NumberTheory/ClassFieldTheory/Local/ExplicitCyclotomicSymbol/ArtinMap.lean`.
* `ZMod.orderOf_unitOfCoprime_pow_sub_one` — for `q > 1` and `N > 0`, the class of `q`
  in `(ZMod (q ^ N - 1))ˣ` has exact order `N`, by `TauCeti.ZMod.orderOf_natCast_pow_sub_one`;
  the coprimality it needs is
  `Nat.coprime_pow_sub_one` from `TauCeti/Data/Nat/GCD.lean`. Its consumers are the cyclotomic
  input to global class field theory in
  `TauCeti/NumberTheory/ClassFieldTheory/Global/Cyclotomic/Input.lean` and the cyclotomic
  normalization of the local Artin map in
  `TauCeti/NumberTheory/ClassFieldTheory/Local/ExplicitCyclotomicSymbol/ArtinMap.lean`.
* `ZMod.unitOfIsCoprime_div_eq_iff` — two quotients `a / b` and `a' / b'` of integer
  units modulo `n` agree exactly when `n ∣ a b' - a' b`. Its consumer is the cusp label of
  `Γ₀(N)` in `TauCeti/NumberTheory/ModularForms/CongruenceSubgroups/Cusp/Count.lean`.
* `ZMod.mul_val_inv_modEq_one` — for `m` coprime to `n`, `(m⁻¹ : ZMod n).val` is an inverse of
  `m` modulo `n`, as a `Nat.ModEq`. Its consumer is the distribution relation for `1 - ζ` in
  `TauCeti/NumberTheory/Cyclotomic/DistributionRelation.lean`.
* `ZMod.mul_inv_eq_iff_eq_mul_of_isUnit`: for a unit `a` of `ZMod d`, `b a⁻¹ = c` exactly
  when `b = c a`. Its consumer is the moment identities of the multiplicative energy in
  `TauCeti/NumberTheory/Burgess/MultiplicativeEnergy.lean`.
-/

public section

variable {d : ℕ}

/-- An integer is a unit modulo the absolute value of `d` exactly when it is coprime to `d`.
This includes negative and zero moduli. -/
theorem ZMod.isUnit_intCast_natAbs_iff_isCoprime (n d : ℤ) :
    IsUnit (n : ZMod d.natAbs) ↔ IsCoprime n d := by
  rw [ZMod.coe_int_isUnit_iff_isCoprime, isCoprime_comm]
  simp only [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]

/-- **An integer is a unit mod `d` exactly when it is coprime to `d`.** The `Int.gcd` form is
what consumers of `Nat.Coprime` want; `ZMod.coe_int_isUnit_iff_isCoprime` states the same
equivalence with `IsCoprime` over `ℤ` on the right, in the opposite argument order. -/
theorem Int.isUnit_intCast_iff_gcd_eq_one {a : ℤ} :
    IsUnit (a : ZMod d) ↔ Int.gcd a d = 1 :=
  (ZMod.coe_int_isUnit_iff_isCoprime _ _).trans
    (isCoprime_comm.trans Int.isCoprime_iff_gcd_eq_one)

/-- The absolute value of the integer `ZMod.cast` of a residue is its `ZMod.val`: for `d ≠ 0` the
cast is the least nonnegative representative, and at level `0` the cast is the identity on `ℤ` and
`ZMod.val` is `Int.natAbs`. -/
@[simp]
theorem ZMod.natAbs_cast (x : ZMod d) : (ZMod.cast x : ℤ).natAbs = x.val := by
  rcases d with _ | d
  · -- level `0`: `ZMod 0` is `ℤ` by definition, `ZMod.cast` is the identity and `ZMod.val` is
    -- `Int.natAbs`
    rfl
  · rw [ZMod.cast_eq_val, Int.natAbs_natCast]

/-- **Every unit of `ZMod d` is `ZMod.unitOfCoprime` of a natural number coprime to `d`.**
A property of all units may therefore be checked on the units of this shape. -/
theorem ZMod.exists_unitOfCoprime_eq [NeZero d] (u : (ZMod d)ˣ) :
    ∃ (m : ℕ) (hm : Nat.Coprime m d), ZMod.unitOfCoprime m hm = u :=
  ⟨(u : ZMod d).val, ZMod.val_coe_unit_coprime u, ZMod.unitsEquivCoprime.symm_apply_apply u⟩

/-- **Every unit of `ZMod d` is `ZMod.unitOfCoprime` of an odd natural number.** For even `d`
every number coprime to `d` is odd; for odd `d`, one of `m` and `m + d` is odd. -/
theorem ZMod.exists_odd_unitOfCoprime_eq [NeZero d] (u : (ZMod d)ˣ) :
    ∃ (m : ℕ) (hm : Nat.Coprime m d), Odd m ∧ ZMod.unitOfCoprime m hm = u := by
  obtain ⟨m, hm, rfl⟩ := ZMod.exists_unitOfCoprime_eq u
  by_cases hmo : Odd m
  · exact ⟨m, hm, hmo, rfl⟩
  -- `m` is even, so `d` is odd and `m + d` is an odd representative of the same class.
  have hme : Even m := Nat.not_odd_iff_even.mp hmo
  have hd : Odd d := Nat.not_even_iff_odd.mp fun hd ↦
    Nat.not_coprime_of_dvd_of_dvd one_lt_two hme.two_dvd hd.two_dvd hm
  refine ⟨m + d, Nat.coprime_add_self_left.mpr hm, hme.add_odd hd, Units.ext ?_⟩
  simp [ZMod.coe_unitOfCoprime]

/-- **A unit modulo `d` lifts to an integer coprime to `n d`**, for every `n ≠ 0`. For `d ≠ 0`
this is the surjectivity of `ZMod.unitsMap` from `ZMod (n d)`; for `d = 0` the unit is `±1`. -/
theorem ZMod.exists_isCoprime_mul_intCast_eq (n : ℕ) [NeZero n] (u : (ZMod d)ˣ) :
    ∃ t : ℤ, IsCoprime t ((n * d : ℕ) : ℤ) ∧ ((t : ℤ) : ZMod d) = u := by
  rcases eq_or_ne d 0 with rfl | hd
  · obtain ⟨t, ht⟩ := ZMod.intCast_surjective (u : ZMod 0)
    refine ⟨t, ?_, ht⟩
    rw [mul_zero]
    exact Int.isCoprime_iff_gcd_eq_one.mpr (Int.isUnit_intCast_iff_gcd_eq_one.mp (ht ▸ u.isUnit))
  · have : NeZero d := ⟨hd⟩
    obtain ⟨e, he⟩ := ZMod.unitsMap_surjective (Dvd.intro_left n rfl : d ∣ n * d) u
    refine ⟨(e : ZMod (n * d)).val,
      Nat.isCoprime_iff_coprime.mpr (ZMod.val_coe_unit_coprime e), ?_⟩
    have := congrArg Units.val he
    rw [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_coe, ZMod.castHom_apply,
      ZMod.cast_eq_val] at this
    rw [Int.cast_natCast]
    exact this

-- Deliberately not `@[simp]`: the right-hand side needs coprimality proofs for `m` and `n`
-- separately, which `simp` cannot synthesise from the left-hand side, so Mathlib's `simpNF`
-- linter reports that the lemma would never apply.

/-- **Reducing `ZMod.unitOfCoprime` to a divisor of the modulus.** The class of `a` modulo `n`
reduces to the class of `a` modulo `m` for `m ∣ n`. -/
@[simp]
theorem ZMod.unitsMap_unitOfCoprime {m n : ℕ} (hmn : m ∣ n) {a : ℕ} (ha : Nat.Coprime a n) :
    ZMod.unitsMap hmn (ZMod.unitOfCoprime a ha) =
      ZMod.unitOfCoprime a (ha.coprime_dvd_right hmn) :=
  Units.ext (by rw [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime,
    ZMod.cast_natCast hmn])

namespace ZMod

end ZMod
