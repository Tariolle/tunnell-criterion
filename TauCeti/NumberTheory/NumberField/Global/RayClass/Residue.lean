/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.RayClass.Basic
public import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
public import TauCeti.RingTheory.DedekindDomain.SInteger.Congruence
import TauCeti.RingTheory.Ideal.Quotient.DedekindDomain
public import Backport.Patch.Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Backport.Patch.Mathlib.Algebra.Star.Module
public import Backport.Patch.Mathlib.Algebra.Star.StarAlgHom
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.Constructions
public import Backport.Patch.Mathlib.RingTheory.Ideal.Quotient.Operations
public import Backport.Patch.Mathlib.RingTheory.Int.Basic


/-!
For a modulus `𝔪` of a number field `K`, this file constructs the reduction homomorphism from
the elements of `Kˣ` that are units at the primes dividing `𝔪.finitePart` to the units of
`𝓞 K ⧸ 𝔪.finitePart`.

The generic ring map `Ideal.sIntegerToQuotient` supplies the construction. An element `x` in
`primeToSubgroup 𝔪` can be written as `x = a / b` with the denominator
congruent to one modulo the finite part. The class of `a` modulo `𝔪.finitePart` is independent
of this presentation and defines `residueHom 𝔪`. Its kernel records exactly the finite-place
conditions in `IsCongrOne`, and every residue unit is attained: a nonzero integral representative
of a unit class is already prime to the finite part, so it is itself a field unit reducing to that
class.

* `TauCeti.GlobalNumberFields.residue`: the residue-ring-valued reduction homomorphism.
* `TauCeti.GlobalNumberFields.residueHom`: its residue-unit-valued form.
* `TauCeti.GlobalNumberFields.finiteUnitsMap`: the transition map on residue units when the
  modulus grows.

* `Ideal.exists_algebraMap_eq_mul_and_sub_one_mem_of_valuation_le_one`: a locally integral element
  has a denominator congruent to one modulo an ideal, over an arbitrary Dedekind domain.
* `TauCeti.GlobalNumberFields.residue_eq_one_iff`: reduction to one is equivalent to the
  finite-place conditions in `IsCongrOne`.
* `TauCeti.GlobalNumberFields.residueHom_eq_one_of_mem_congruenceSubgroup`: an element congruent to
  one maps to one under reduction.
* `TauCeti.GlobalNumberFields.isCongrOne_iff_residueHom_eq_one_of_finitePart_eq`: for two moduli
  with the same finite part, congruence to one modulo one of them is reduction to one modulo the
  other together with positivity at its real places.
* `IsCongrOne.exists_sub_one_mem_and_ne_zero_and_isTotallyPositive_and_algebraMap_eq_mul`:
  an element congruent to one is a quotient of two algebraic integers congruent to one, the
  denominator nonzero and totally positive.
* `TauCeti.GlobalNumberFields.residueHom_surjective`: every residue unit modulo the finite part is
  the reduction of an element of `Kˣ` that is a unit at that finite part.
* `TauCeti.GlobalNumberFields.finiteUnitsMap_refl` and
  `TauCeti.GlobalNumberFields.finiteUnitsMap_comp_finiteUnitsMap`: the transition maps are
  functorial in finite-part divisibility.
* `TauCeti.GlobalNumberFields.finiteUnitsMap_residueHom`: reduction commutes with changing the
  modulus.
* `TauCeti.GlobalNumberFields.finiteUnitsMap_surjective`: every residue unit lifts to a larger
  finite modulus.

* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §1.
* S. Lang, *Algebraic Number Theory*, Chapter VI, §1.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped nonZeroDivisors NumberField

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

/-! ### Reduction modulo the finite part -/

/-- **The reduction of an element that is a unit at the finite part of `𝔪`**: the class modulo
`𝔪.finitePart` of a numerator in any presentation `x = a / b` with `b ≡ 1 mod 𝔪.finitePart`.  The
class does not depend on the presentation (`residue_eq`). -/
noncomputable def residue (𝔪 : Modulus K) : primeToSubgroup 𝔪 →* 𝓞 K ⧸ 𝔪.finitePart where
  toFun x := 𝔪.finitePart.sIntegerToQuotient (K := K)
    ⟨((x : Kˣ) : K), fun v hv ↦ (mem_primeToSubgroup.mp x.property v (by simpa using hv)).le⟩
  map_one' := map_one (𝔪.finitePart.sIntegerToQuotient (K := K))
  map_mul' x y := map_mul (𝔪.finitePart.sIntegerToQuotient (K := K))
    ⟨((x : Kˣ) : K), fun v hv ↦ (mem_primeToSubgroup.mp x.property v (by simpa using hv)).le⟩
    ⟨((y : Kˣ) : K), fun v hv ↦ (mem_primeToSubgroup.mp y.property v (by simpa using hv)).le⟩

/-- **The reduction is computed by any presentation with denominator congruent to one.** -/
theorem residue_eq {𝔪 : Modulus K} (x : primeToSubgroup 𝔪) {a b : 𝓞 K}
    (hb : b - 1 ∈ 𝔪.finitePart)
    (hab : algebraMap (𝓞 K) K a = algebraMap (𝓞 K) K b * ((x : Kˣ) : K)) :
    residue 𝔪 x = Ideal.Quotient.mk 𝔪.finitePart a := by
  exact 𝔪.finitePart.sIntegerToQuotient_eq _ hb hab

/-- **Reduction modulo the finite part of a modulus**, as a homomorphism from the elements that are
units at the primes dividing `𝔪.finitePart` to the residue units.  This is the carrier of the
residue-unit factor in the ray class number formula. -/
noncomputable def residueHom (𝔪 : Modulus K) :
    primeToSubgroup 𝔪 →* (𝓞 K ⧸ 𝔪.finitePart)ˣ :=
  MonoidHom.toHomUnits (residue 𝔪)

@[simp] theorem coe_residueHom (𝔪 : Modulus K) (x : primeToSubgroup 𝔪) :
    ((residueHom 𝔪 x : (𝓞 K ⧸ 𝔪.finitePart)ˣ) : 𝓞 K ⧸ 𝔪.finitePart) = residue 𝔪 x :=
  MonoidHom.coe_toHomUnits _ x

/-- **Reduction to one is exactly congruence to one at the primes dividing the finite part.**  The
reduction carries the finite conditions of `IsCongrOne` and nothing else, so the archimedean
conditions are independent of it and have to be supplied separately. -/
theorem residue_eq_one_iff {𝔪 : Modulus K} (x : primeToSubgroup 𝔪) :
    residue 𝔪 x = 1 ↔ ∀ v : HeightOneSpectrum (𝓞 K), v.asIdeal ∣ 𝔪.finitePart →
      v.valuation K (((x : Kˣ) : K) - 1) ≤ WithZero.exp (-(𝔪.exponent v : ℤ)) := by
  simp only [Modulus.exponent_def]
  exact 𝔪.finitePart.sIntegerToQuotient_eq_one_iff 𝔪.finitePart_ne_bot
      ⟨((x : Kˣ) : K), fun v hv ↦ (mem_primeToSubgroup.mp x.property v (by simpa using hv)).le⟩

/-- **An element reducing to one and positive at the real places of `𝔪` is congruent to one.** -/
theorem isCongrOne_of_residue_eq_one {𝔪 : Modulus K} {x : Kˣ} (hx : x ∈ primeToSubgroup 𝔪)
    (hres : residue 𝔪 ⟨x, hx⟩ = 1)
    (hpos : ∀ w ∈ 𝔪.infinitePart, 0 < InfinitePlace.embedding_of_isReal w.property (x : K)) :
    IsCongrOne 𝔪 x :=
  isCongrOne_iff.mpr ⟨(residue_eq_one_iff ⟨x, hx⟩).mp hres, hpos⟩

/-- **An element congruent to one modulo `𝔪` reduces to one**: the congruence subgroup lies in the
kernel of `residueHom 𝔪`. -/
theorem residueHom_eq_one_of_mem_congruenceSubgroup {𝔪 : Modulus K} {x : primeToSubgroup 𝔪}
    (hx : (x : Kˣ) ∈ congruenceSubgroup 𝔪) : residueHom 𝔪 x = 1 := by
  refine Units.ext ?_
  rw [coe_residueHom, Units.val_one]
  exact (residue_eq_one_iff x).mpr fun v hv ↦
    (mem_congruenceSubgroup.mp hx).valuation_sub_one_le hv

/-! ### Surjectivity of the reduction -/

/-- **Every residue unit modulo the finite part is the reduction of a field unit prime to it.**
This is what makes the residue-unit factor of the ray class number formula the *whole* of
`(𝓞 K ⧸ 𝔪.finitePart)ˣ` rather than the image of the algebraic integers prime to `𝔪`. -/
theorem residueHom_surjective (𝔪 : Modulus K) : Function.Surjective (residueHom 𝔪) := by
  intro u
  obtain ⟨z, hz⟩ := 𝔪.finitePart.units_map_sIntegerToQuotient_surjective
    (K := K) u
  let e := Set.unitEquivUnitsInteger
    ({v : HeightOneSpectrum (𝓞 K) | v.asIdeal ∣ 𝔪.finitePart}ᶜ) K
  let y := e.symm z
  have hy : (y : Kˣ) ∈ primeToSubgroup 𝔪 := mem_primeToSubgroup.mpr fun v hv ↦
    Set.unit_valuation_eq_one _ K y (by simpa using hv)
  refine ⟨⟨y, hy⟩, Units.ext ?_⟩
  rw [coe_residueHom]
  calc
    residue 𝔪 ⟨y, hy⟩ = 𝔪.finitePart.sIntegerToQuotient (e y).val := by
      apply congrArg (𝔪.finitePart.sIntegerToQuotient (K := K))
      exact Subtype.ext (Set.val_unitEquivUnitsInteger_apply_coe _ K y).symm
    _ = 𝔪.finitePart.sIntegerToQuotient z.val :=
      congrArg (fun t ↦ 𝔪.finitePart.sIntegerToQuotient t.val) (e.apply_symm_apply z)
    _ = u.val := congrArg Units.val hz

/-! ### Transition maps for residue units -/


/-- The reduction map on residue units from a larger finite part to a divisor of it.  It is induced
by the canonical quotient map between the two ideal quotients; in particular, it does not choose a
ring-level inverse. -/
noncomputable def finiteUnitsMap {𝔪 𝔫 : Modulus K} (h : 𝔪.finitePart ∣ 𝔫.finitePart) :
    ((𝓞 K) ⧸ 𝔫.finitePart)ˣ →* ((𝓞 K) ⧸ 𝔪.finitePart)ˣ :=
  Units.map (Ideal.Quotient.factor (Ideal.le_of_dvd h)).toMonoidHom

/-- The value of the transition map is the image under the canonical quotient map of the
underlying residue-unit value. -/
@[simp]
theorem coe_finiteUnitsMap {𝔪 𝔫 : Modulus K} (h : 𝔪.finitePart ∣ 𝔫.finitePart)
    (x : ((𝓞 K) ⧸ 𝔫.finitePart)ˣ) :
    (finiteUnitsMap h x : (𝓞 K) ⧸ 𝔪.finitePart) =
      Ideal.Quotient.factor (Ideal.le_of_dvd h)
        (x : (𝓞 K) ⧸ 𝔫.finitePart) := by
  rfl

end TauCeti.GlobalNumberFields
