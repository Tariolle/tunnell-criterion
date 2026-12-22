/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Approximation.Weak
public import TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteIdeal
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Congruence
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Basic
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Exact
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Finite
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup
public import TauCeti.RingTheory.DedekindDomain.Ideal.Away


/-!
Let `K` be a number field and `𝔪` a modulus.  This file constructs the surjective homomorphism
```
rayClassQuotient 𝔪 : IdeleClassGroup' (𝓞 K) K →* RayClassGroup 𝔪
```
and identifies its kernel with the ray subgroup `raySubgroup 𝔪`, so that the ray class group is
the quotient of the idele class group by the image of the idele congruence subgroup.

The map is described on the ideles congruent to one modulo `𝔪` (`ideleCongrOneSubgroup 𝔪`): such
an idele is a unit at every finite divisor of `𝔪`, so the fractional ideal of its finite component
is prime to `𝔪`, and the idele is sent to the ray class of that ideal
(`rayClassQuotient_mk_of_mem`).  By weak approximation at the places of `𝔪`, every idele becomes
congruent to one after multiplication by a principal idele
(`exists_unitEmbedding_mul_mem_ideleCongrOneSubgroup`), and a principal idele that is congruent to
one comes from an element of `Kˣ` congruent to one, whose principal ideal lies in the ray.  So the
description determines a well-defined homomorphism on idele classes.

* `TauCeti.GlobalNumberFields.rayClassQuotient`: the homomorphism from the idele class group onto
  the ray class group of `𝔪`.

* `TauCeti.GlobalNumberFields.exists_unitEmbedding_mul_mem_ideleCongrOneSubgroup`: every idele is
  congruent to one modulo `𝔪` after multiplication by a principal idele.
* `TauCeti.GlobalNumberFields.rayClassQuotient_mk_of_mem`: the image of the class of an idele
  congruent to one is the ray class of the fractional ideal of its finite component.
* `TauCeti.GlobalNumberFields.rayClassQuotient_surjective`: the map is surjective.
* `TauCeti.GlobalNumberFields.ker_rayClassQuotient`: its kernel is `raySubgroup 𝔪`.
* `TauCeti.GlobalNumberFields.finiteIndex_raySubgroup`: hence the ray subgroup has finite index.
* `TauCeti.GlobalNumberFields.classMap_comp_rayClassQuotient`: the maps are compatible with the
  transition maps between ray class groups.
* `TauCeti.GlobalNumberFields.raySubgroup_le_raySubgroup_iff`: for `𝔪 ∣ 𝔫`, the ray subgroup of
  `𝔪` lies in that of `𝔫` exactly when the transition map from `𝔫` to `𝔪` is injective.
* `TauCeti.GlobalNumberFields.rayClassQuotient_ofAdicCompletion_of_isUniformizer`: the idele that
  is a uniformizer at a finite place `v` outside `𝔪` and `1` elsewhere is sent to the ray class of
  the prime `v`.
* `TauCeti.GlobalNumberFields.ideleClassGroup_hom_ext_of_raySubgroup_le`: two homomorphisms out of
  the idele class group that kill `raySubgroup 𝔪` are equal once they agree on the uniformizers at
  the finite places outside `𝔪`.
* `TauCeti.GlobalNumberFields.rayClassQuotient_ofCompletion_neg_one`: the idele that is `-1` at
  one real place of `𝔪` and `1` elsewhere is sent to the ray class of the trivial residue and the
  sign pattern that is `-1` exactly at that place.

* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §1, Proposition 1.9.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsDedekindDomain.FiniteAdeleRing
  NumberField
open scoped NumberField nonZeroDivisors

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K] {𝔪 : Modulus K}

/-! ### Representatives congruent to one -/

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2000000 in
/-- **Every idele is congruent to one after multiplication by a principal idele.**  This is weak
approximation at the finite divisors and the real places of `𝔪`: an element of `K` close enough to
the inverse of the idele at those places makes the product a principal unit of the prescribed level
at each finite divisor and positive at each selected real place. -/
theorem exists_unitEmbedding_mul_mem_ideleCongrOneSubgroup (𝔪 : Modulus K)
    (x : IdeleGroup' (𝓞 K) K) :
    ∃ α : Kˣ, IdeleGroup'.unitEmbedding (𝓞 K) K α * x ∈ ideleCongrOneSubgroup 𝔪 := by
  -- The components of `x` at the real places of `𝔪`, read in `ℝ`; they are nonzero.
  set r : 𝔪.infinitePart → ℝ := fun w ↦
    InfinitePlace.Completion'.extensionEmbeddingOfIsReal w.val.property
      (w.val.val.ideleInfiniteCoord x : w.val.val.Completion') with hr_def
  have hr (w : 𝔪.infinitePart) : r w ≠ 0 :=
    (map_ne_zero _).mpr (w.val.val.ideleInfiniteCoord x).ne_zero
  -- The open set of targets at the places of `𝔪` for which the product is congruent to one.
  let U : Set ((∀ v : 𝔪.support, v.val.adicCompletion K) × (∀ _ : 𝔪.infinitePart, ℝ)) :=
    {p | (∀ v : 𝔪.support, Valued.v (p.1 v * (v.val.ideleFiniteCoord x : v.val.adicCompletion K) -
        1)
        ≤ WithZero.exp (-(𝔪.exponent v.val : ℤ))) ∧ ∀ w : 𝔪.infinitePart, 0 < p.2 w * r w}
  have hU : IsOpen U := by
    simp only [U, Set.ofPred_and, Set.ofPred_forall]
    refine (isOpen_iInter_of_finite fun v ↦ ?_).inter (isOpen_iInter_of_finite fun w ↦ ?_)
    · exact (v.val.isOpen_setOf_valued_le (K := K) WithZero.exp_ne_zero).preimage
        (f := fun p : (∀ v : 𝔪.support, v.val.adicCompletion K) × (∀ _ : 𝔪.infinitePart, ℝ) ↦
          p.1 v * (v.val.ideleFiniteCoord x : v.val.adicCompletion K) - 1) (by fun_prop)
    · exact isOpen_lt continuous_const (by fun_prop)
  have hp₀ : ((fun v : 𝔪.support ↦
      (((v.val.ideleFiniteCoord x)⁻¹ : (v.val.adicCompletion K)ˣ) : v.val.adicCompletion K)),
        fun w ↦ (r w)⁻¹) ∈ U :=
    ⟨fun v ↦ by simp only [Units.inv_mul, sub_self, map_zero, zero_le],
      fun w ↦ by simp [inv_mul_cancel₀ (hr w)]⟩
  obtain ⟨α, hαf, hαi⟩ := (denseRange_algebraMap_embedding_of_isReal 𝔪.support
    𝔪.infinitePart).exists_mem_open hU ⟨_, hp₀⟩
  -- An element of `Kˣ` meeting the targets makes the product congruent to one.
  have key (β : Kˣ)
      (hf : ∀ v : 𝔪.support, Valued.v (algebraMap K (v.val.adicCompletion K) (β : K) *
        (v.val.ideleFiniteCoord x : v.val.adicCompletion K) - 1) ≤
          WithZero.exp (-(𝔪.exponent v.val : ℤ)))
      (hi : ∀ w : 𝔪.infinitePart, 0 < InfinitePlace.embedding_of_isReal w.val.property
          (β : K) * r w) :
      IdeleGroup'.unitEmbedding (𝓞 K) K β * x ∈ ideleCongrOneSubgroup 𝔪 := by
    refine mem_ideleCongrOneSubgroup_iff.mpr ⟨fun v hv ↦ ?_, fun w hw ↦ ?_⟩
    · rw [map_mul, Units.val_mul, HeightOneSpectrum.ideleFiniteCoord_unitEmbedding,
        Units.coe_map]
      simpa using hf ⟨v, (Modulus.mem_support_iff 𝔪 v).mpr hv⟩
    · rw [map_mul, Units.val_mul, map_mul, InfinitePlace.ideleInfiniteCoord_unitEmbedding]
      simpa [hr_def, NumberField.InfinitePlace.Completion'.algebraMap_apply_eq_coe]
        using hi ⟨w, hw⟩
  by_cases hα : α = 0
  · -- Then `𝔪` has no finite divisor and no real place, since `0` meets none of the targets.
    subst hα
    refine ⟨1, key 1 (fun v ↦ absurd (𝔪.valued_eq_one_of_valued_sub_one_le
      ((Modulus.mem_support_iff 𝔪 v.val).mp v.property) (hαf v)) ?_) fun w ↦ absurd (hαi w) ?_⟩ <;>
      simp
  · exact ⟨Units.mk0 α hα, key _ hαf hαi⟩

/-! ### The ray class of an idele congruent to one -/

/-! ### The ray class of an idele class -/

/-! ### Uniformizers at finite places -/

/-! ### Signs at the real places -/

end TauCeti.GlobalNumberFields
