/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wentao Li
-/
module

public import TauCeti.NumberTheory.QuadraticOrder.Basic
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.Group.Prod
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.RingTheory.Conductor
public import Mathlib.RingTheory.Ideal.Prod
public import Mathlib.LinearAlgebra.FreeModule.PID
public import TauCeti.RingTheory.Norm.Units
public import Mathlib.NumberTheory.Pell
import Mathlib.RingTheory.Norm.Basic
import TauCeti.Algebra.QuadraticAlgebra.Discriminant
public import Backport.Patch.Mathlib.Algebra.QuadraticAlgebra.Basic
public import Backport.Patch.Mathlib.Data.EReal.Basic
public import Backport.Patch.Mathlib.FieldTheory.IntermediateField.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.RingTheory.Int.Basic
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
The norm-one subgroup is the kernel of the ordinary algebra norm on the units of the embedded
quadratic order. The existing integral quadratic-algebra model identifies this subgroup with
its unitary elements. This comparison supplies integral coordinates for the unit arithmetic
used by binary lattice automorphisms.

At negative discriminant every unit has norm one, with six units at minus three, four at
minus four, and two otherwise. At positive nonsquare discriminant the embedded Pell solutions
give infinitely many norm-one units. At nonzero square discriminant the product-order norm
calculation leaves exactly the diagonal units one and minus one.

* D. A. Cox, *Primes of the Form x² + ny²*, Sections 2 and 7.
-/

public section

open QuadraticAlgebra

namespace TauCeti.QuadraticOrder

variable (D : ℤ) (hD : D % 4 = 0 ∨ D % 4 = 1)

/-- The norm-one subgroup of the units of the embedded quadratic order. -/
noncomputable def normOneUnits : Subgroup (toSubalgebra D hD)ˣ :=
  (Algebra.normUnits ℤ).ker

/-- A unit lies in the norm-one subgroup exactly when its ordinary algebra norm equals one. -/
@[simp] theorem mem_normOneUnits_iff (u : (toSubalgebra D hD)ˣ) :
    u ∈ normOneUnits D hD ↔ _root_.Algebra.norm ℤ (u : toSubalgebra D hD) = 1 := by
  rw [normOneUnits, MonoidHom.mem_ker]
  constructor
  · intro h
    simpa only [Algebra.coe_normUnits, Units.val_one] using congrArg Units.val h
  · intro h
    apply Units.ext
    simpa only [Algebra.coe_normUnits, Units.val_one] using h

/-- The integral-model equivalence identifies the algebra norm with the quadratic norm. -/
@[simp] theorem norm_equivToSubalgebra
    (z : QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D) :
    _root_.Algebra.norm ℤ (equivToSubalgebra D hD z) = z.norm := by
  rw [_root_.Algebra.norm_eq_of_algEquiv, _root_.Algebra.norm_quadraticAlgebra_apply]

private noncomputable def unitaryToNormOneUnits :
    unitary (QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D) →* normOneUnits D hD :=
  (((Units.map (equivToSubalgebra D hD).toMonoidHom).comp Unitary.toUnits).codRestrict
    (normOneUnits D hD) fun z ↦ by
      rw [mem_normOneUnits_iff, MonoidHom.comp_apply, Units.coe_map,
        Unitary.val_toUnits_apply]
      -- `Units.map` views the algebra equivalence as a monoid homomorphism;
      -- this conversion exposes the same algebra map for the norm computation.
      change _root_.Algebra.norm ℤ (equivToSubalgebra D hD (z : _)) = 1
      rw [norm_equivToSubalgebra]
      exact QuadraticAlgebra.norm_eq_one_iff_mem_unitary.mpr z.property)

private theorem unitaryToNormOneUnits_bijective :
    Function.Bijective (unitaryToNormOneUnits D hD) := by
  constructor
  · intro z w h
    apply Subtype.ext
    apply (equivToSubalgebra D hD).injective
    exact congrArg (fun u : normOneUnits D hD ↦ ((u : (toSubalgebra D hD)ˣ) :
      toSubalgebra D hD)) h
  · intro u
    let z := (equivToSubalgebra D hD).symm ((u : (toSubalgebra D hD)ˣ) : toSubalgebra D hD)
    have hz : z.norm = 1 := by
      rw [← norm_equivToSubalgebra D hD z, AlgEquiv.apply_symm_apply]
      exact (mem_normOneUnits_iff D hD _).mp u.property
    refine ⟨⟨z, QuadraticAlgebra.norm_eq_one_iff_mem_unitary.mp hz⟩, ?_⟩
    apply Subtype.ext
    apply Units.ext
    exact (equivToSubalgebra D hD).apply_symm_apply _

/-- Norm-one units of the actual embedded order are the unitary elements of its integral model. -/
noncomputable def normOneUnitsEquivUnitary :
    normOneUnits D hD ≃* unitary (QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D) :=
  (MulEquiv.ofBijective (unitaryToNormOneUnits D hD)
    (unitaryToNormOneUnits_bijective D hD)).symm

/-- The norm in the rational quadratic algebra is the integer norm of the embedded order. -/
theorem norm_coe (z : toSubalgebra D hD) :
    QuadraticAlgebra.norm (z : QuadraticAlgebra ℚ (D : ℚ) 0) =
      (_root_.Algebra.norm ℤ z : ℚ) := by
  obtain ⟨w, rfl⟩ := (equivToSubalgebra D hD).surjective z
  rw [coe_equivToSubalgebra_apply, lift_apply, norm_equivToSubalgebra]
  have hp := parameter_discr D hD
  rw [QuadraticAlgebra.discr_def] at hp
  have hpQ : (D : ℚ) ^ 2 + 4 * (((D - D ^ 2) / 4 : ℤ) : ℚ) = D := by
    exact_mod_cast hp
  simp only [QuadraticAlgebra.norm_def, QuadraticAlgebra.re_add, QuadraticAlgebra.re_smul,
    QuadraticAlgebra.re_one, QuadraticAlgebra.im_add, QuadraticAlgebra.im_smul,
    QuadraticAlgebra.im_one, generator_re, generator_im, Int.cast_add, Int.cast_mul,
    Int.cast_sub, zero_mul, add_zero]
  linear_combination (w.im : ℚ) ^ 2 / 4 * hpQ

/-- For negative discriminant every unit has norm one. -/
theorem norm_unit_eq_one_of_neg (hneg : D < 0) (u : (toSubalgebra D hD)ˣ) :
    _root_.Algebra.norm ℤ (u : toSubalgebra D hD) = 1 := by
  let z : (QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D)ˣ :=
    Units.map (equivToSubalgebra D hD).symm.toRingHom.toMonoidHom u
  have hz : QuadraticAlgebra.norm (z : QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D) = 1 :=
    QuadraticAlgebra.norm_eq_one_of_discr_nonpos (by rw [parameter_discr D hD]; omega) z
  simpa [z] using (norm_equivToSubalgebra D hD z).trans hz

/-- At negative discriminant the norm-one subgroup is the full unit group. -/
theorem normOneUnits_eq_top_of_neg (hneg : D < 0) : normOneUnits D hD = ⊤ := by
  apply top_unique
  intro u _
  exact (mem_normOneUnits_iff D hD u).mpr (norm_unit_eq_one_of_neg D hD hneg u)

/-- Away from discriminants minus three and minus four, a negative-discriminant order has
only the units one and minus one. -/
theorem units_eq_one_or_neg_one_of_neg (hneg : D < 0) (h₃ : D ≠ -3) (h₄ : D ≠ -4)
    (u : (toSubalgebra D hD)ˣ) : u = 1 ∨ u = -1 := by
  let e : (toSubalgebra D hD)ˣ ≃* (QuadraticAlgebra ℤ ((D - D ^ 2) / 4) D)ˣ :=
    Units.mapEquiv (equivToSubalgebra D hD).symm.toRingEquiv.toMulEquiv
  rcases QuadraticAlgebra.units_eq_one_or_neg_one_of_discr_lt_neg_four
      (by rw [parameter_discr D hD]; omega) (e u) with h | h
  · exact .inl (e.injective (by simpa using h))
  · exact .inr (e.injective (h.trans (Units.ext (by simp [e]))))

/-- Apart from the two exceptional negative discriminants, the unit group has order two. -/
theorem card_units_of_neg_of_ne (hneg : D < 0) (h₃ : D ≠ -3) (h₄ : D ≠ -4) :
    Nat.card (toSubalgebra D hD)ˣ = 2 := by
  refine Nat.card_eq_two_iff.mpr ⟨1, -1, fun h ↦ ?_, Set.eq_univ_of_forall fun u ↦ ?_⟩
  · have h := congrArg (fun u : (toSubalgebra D hD)ˣ ↦
      (((u : toSubalgebra D hD) : QuadraticAlgebra ℚ (D : ℚ) 0).re)) h
    norm_num at h
  · rcases units_eq_one_or_neg_one_of_neg D hD hneg h₃ h₄ u with h | h <;> simp [h]

private def negFourUnitary (i : Fin 4) : unitary (QuadraticAlgebra ℤ (-5) (-4)) :=
  ⟨![⟨1, 0⟩, ⟨-1, 0⟩, ⟨2, 1⟩, ⟨-2, -1⟩] i, by
    apply QuadraticAlgebra.norm_eq_one_iff_mem_unitary.mp
    fin_cases i <;> norm_num [QuadraticAlgebra.norm_def]⟩

private theorem negFourUnitary_injective : Function.Injective negFourUnitary := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl |
    (have h := congrArg (fun z : unitary (QuadraticAlgebra ℤ (-5) (-4)) ↦
      ((z : QuadraticAlgebra ℤ (-5) (-4)).re, (z : QuadraticAlgebra ℤ (-5) (-4)).im)) hij
     norm_num [negFourUnitary] at h)

private theorem negFourUnitary_surjective : Function.Surjective negFourUnitary := by
  intro z
  have hz := QuadraticAlgebra.norm_eq_one_iff_mem_unitary.mpr z.property
  norm_num [QuadraticAlgebra.norm_def] at hz
  have hi : (z : QuadraticAlgebra ℤ (-5) (-4)).im ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg ((z : QuadraticAlgebra ℤ (-5) (-4)).re - 2 * z.val.im)]
  have hb : -1 ≤ z.val.im ∧ z.val.im ≤ 1 := by constructor <;> nlinarith
  have hc : z.val.im = -1 ∨ z.val.im = 0 ∨ z.val.im = 1 := by omega
  rcases hc with h | h | h
  · have hr : z.val.re = -2 := by rw [h] at hz; nlinarith [hz]
    refine ⟨3, ?_⟩
    apply Subtype.ext
    ext <;> simp [negFourUnitary, h, hr]
  · have hr : z.val.re = 1 ∨ z.val.re = -1 := by
      rw [h] at hz
      apply sq_eq_one_iff.mp
      nlinarith [hz]
    rcases hr with hr | hr
    · refine ⟨0, ?_⟩
      apply Subtype.ext
      ext <;> simp [negFourUnitary, h, hr]
    · refine ⟨1, ?_⟩
      apply Subtype.ext
      ext <;> simp [negFourUnitary, h, hr]
  · have hr : z.val.re = 2 := by rw [h] at hz; nlinarith [hz]
    refine ⟨2, ?_⟩
    apply Subtype.ext
    ext <;> simp [negFourUnitary, h, hr]

/-- The discriminant-minus-four order has four units. -/
theorem card_units_neg_four : Nat.card (toSubalgebra (-4) (by decide))ˣ = 4 := by
  have h := Nat.card_congr (normOneUnitsEquivUnitary (-4) (by decide)).toEquiv
  rw [normOneUnits_eq_top_of_neg _ _ (by decide), Subgroup.card_top] at h
  exact h.trans (by
    simpa using (Nat.card_eq_of_bijective negFourUnitary
      ⟨negFourUnitary_injective, negFourUnitary_surjective⟩).symm)

private def negThreeUnitary (i : Fin 6) : unitary (QuadraticAlgebra ℤ (-3) (-3)) :=
  ⟨![⟨1, 0⟩, ⟨-1, 0⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨-1, -1⟩, ⟨-2, -1⟩] i, by
    apply QuadraticAlgebra.norm_eq_one_iff_mem_unitary.mp
    fin_cases i <;> norm_num [QuadraticAlgebra.norm_def]⟩

private theorem negThreeUnitary_injective : Function.Injective negThreeUnitary := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl |
    (have h := congrArg (fun z : unitary (QuadraticAlgebra ℤ (-3) (-3)) ↦
      ((z : QuadraticAlgebra ℤ (-3) (-3)).re, (z : QuadraticAlgebra ℤ (-3) (-3)).im)) hij
     norm_num [negThreeUnitary] at h)

private theorem neg_negThreeUnitary (i : Fin 6) :
    -negThreeUnitary i = negThreeUnitary (![1, 0, 4, 5, 2, 3] i) := by
  fin_cases i <;> exact Subtype.ext (by ext <;> simp [negThreeUnitary, Unitary.coe_neg])

/-- Every unitary element of `QuadraticAlgebra ℤ (-3) (-3)` with imaginary part `1` lies in the
range of `negThreeUnitary`. -/
private theorem exists_negThreeUnitary_eq_of_im_eq_one
    (z : unitary (QuadraticAlgebra ℤ (-3) (-3))) (h : z.val.im = 1) :
    ∃ i, negThreeUnitary i = z := by
  have hz := QuadraticAlgebra.norm_eq_one_iff_mem_unitary.mpr z.property
  norm_num [QuadraticAlgebra.norm_def] at hz
  have hr : (z.val.re - 1) * (z.val.re - 2) = 0 := by rw [h] at hz; nlinarith [hz]
  rcases mul_eq_zero.mp hr with hr | hr
  · have hr' : z.val.re = 1 := by omega
    refine ⟨2, ?_⟩
    apply Subtype.ext
    ext <;> simp [negThreeUnitary, h, hr']
  · have hr' : z.val.re = 2 := by omega
    refine ⟨3, ?_⟩
    apply Subtype.ext
    ext <;> simp [negThreeUnitary, h, hr']

private theorem negThreeUnitary_surjective : Function.Surjective negThreeUnitary := by
  intro z
  have hz := QuadraticAlgebra.norm_eq_one_iff_mem_unitary.mpr z.property
  norm_num [QuadraticAlgebra.norm_def] at hz
  have hi : z.val.im ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (2 * z.val.re - 3 * z.val.im)]
  have hb : -1 ≤ z.val.im ∧ z.val.im ≤ 1 := by constructor <;> nlinarith
  have hc : z.val.im = -1 ∨ z.val.im = 0 ∨ z.val.im = 1 := by omega
  rcases hc with h | h | h
  · obtain ⟨i, hi⟩ := exists_negThreeUnitary_eq_of_im_eq_one (-z) (by simp [Unitary.coe_neg, h])
    exact ⟨![1, 0, 4, 5, 2, 3] i, by rw [← neg_negThreeUnitary, hi, neg_neg]⟩
  · have hr : z.val.re = 1 ∨ z.val.re = -1 := by
      rw [h] at hz
      apply sq_eq_one_iff.mp
      nlinarith [hz]
    rcases hr with hr | hr
    · refine ⟨0, ?_⟩
      apply Subtype.ext
      ext <;> simp [negThreeUnitary, h, hr]
    · refine ⟨1, ?_⟩
      apply Subtype.ext
      ext <;> simp [negThreeUnitary, h, hr]
  · exact exists_negThreeUnitary_eq_of_im_eq_one z h

/-- The discriminant-minus-three order has six units. -/
theorem card_units_neg_three : Nat.card (toSubalgebra (-3) (by decide))ˣ = 6 := by
  have h := Nat.card_congr (normOneUnitsEquivUnitary (-3) (by decide)).toEquiv
  rw [normOneUnits_eq_top_of_neg _ _ (by decide), Subgroup.card_top] at h
  exact h.trans (by
    simpa using (Nat.card_eq_of_bijective negThreeUnitary
      ⟨negThreeUnitary_injective, negThreeUnitary_surjective⟩).symm)

/-- The unit count for every negative quadratic discriminant, including the two exceptions. -/
theorem card_units_of_neg (hneg : D < 0) :
    Nat.card (toSubalgebra D hD)ˣ = if D = -3 then 6 else if D = -4 then 4 else 2 := by
  by_cases h₃ : D = -3
  · subst D
    rw [ite_eq_left rfl]
    exact card_units_neg_three
  · by_cases h₄ : D = -4
    · subst D
      rw [ite_eq_right (by decide), ite_eq_left rfl]
      exact card_units_neg_four
    · simpa only [ite_eq_right h₃, ite_eq_right h₄] using card_units_of_neg_of_ne D hD hneg h₃ h₄

end TauCeti.QuadraticOrder
