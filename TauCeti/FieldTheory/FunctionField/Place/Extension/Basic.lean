/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- Proof-only: nontriviality survives restriction along an algebraic extension.
-- Proof-only: linear disjointness transports linear independence of the constants.
-- Proof-only: a surjective valuation is nontrivial.

public import Mathlib.FieldTheory.PurelyInseparable.Tower
public import Mathlib.RingTheory.Valuation.Extension
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import TauCeti.FieldTheory.FunctionField.Place.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Filtration
public import TauCeti.FieldTheory.FunctionField.Place.Map
public import TauCeti.RingTheory.Valuation.Discrete.Normalize
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import TauCeti.RingTheory.Valuation.NontrivialComap
import TauCeti.FieldTheory.IntermediateField.LinearDisjoint
import TauCeti.RingTheory.Valuation.Surjective
public import Backport.Patch.Mathlib.RingTheory.Localization.NumDen
public import Backport.Patch.Mathlib.RingTheory.Trace.Basic
public import Backport.Patch.Mathlib.RingTheory.Valuation.Basic
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
Let `F' / k'` be a field extension lying over `F / k`, with `F'` algebraic over `F`. Restricting
the valuation of a place `P'` of `F' / k'` to `F` gives a valuation of `F` that is trivial on the
constants and — because `F'` is algebraic over `F`, so that a valuation ring of `F'` containing
`F` would be all of `F'` — nontrivial. Normalizing it produces a place `P = P'.restrict k F` of
`F / k`, the place of `F` that `P'` *lies over*, and the index divided out in the normalization
is the **ramification index** `e(P' | P)`. The residue field of `P` embeds in the residue field
of `P'`, and the degree of that extension is the **relative degree** `f(P' | P)`.

The constant field may grow along with `F`: if `k'` is integral over `k` then a valuation of `F'`
is trivial on `k` exactly when it is trivial on `k'`, so the places of `F' / k` and of `F' / k'`
are literally the same objects. That is `TauCeti.Place.constantsEquiv`, which lets a place of
`F' / k'` be produced from data that only sees the smaller constant field `k`.

The main theorem is the bound `e(P' | P) · f(P' | P) ≤ [F' : F]`: residues of elements of `𝒪_{P'}`
that are independent over `F_P`, multiplied by the powers `t^j` of a prime element for `P'` with
`0 ≤ j < e`, are independent over `F`, because the orders of the resulting blocks are pairwise
distinct modulo `e`.

The file also records the action of the valuation ring `𝒪_P` of a place `P` of `F / k` on any
`F`-algebra `F'`, through `F`. That action is not a global instance — for `F' = F` it would
compete with the action of a valuation subring on its own field — so it, and the scalar tower it
sits in, are provided to be reinstalled by consumers with `attribute [local instance 10]`.
For a finite extension, it also records the standard local integral-closure model
`𝒪_P ⊆ 𝒪'_P`: `F'` is the fraction field and the localization of `𝒪'_P` at `(𝒪_P)⁰`; for a
separable extension, `𝒪'_P` is Dedekind and module-finite over `𝒪_P`, and separability transports
to the canonical fraction fields used by Mathlib's different API.

* `TauCeti.Place.constantsEquiv`: the places of `F' / k` are the places of `F' / k'`, for `k'`
  integral over `k`; enlarging the constants by an algebraic extension changes nothing.
* `TauCeti.Place.algebraIntegersExtension` and `TauCeti.Place.isScalarTowerIntegersExtension`: the
  action of the valuation ring of a place of `F / k` on an `F`-algebra `F'`, to be installed
  with `attribute [local instance 10]`.
* `TauCeti.Place.restrict`: the place of `F / k` that a place of `F' / k'` lies over.
* `TauCeti.Place.ramificationIdx`: the ramification index `e(P' | P)`.
* `TauCeti.Place.relativeDegree`: the relative degree `f(P' | P) = [F'_{P'} : F_P]`.
* `TauCeti.Place.ramificationIdxIn`: the ramification index of a place `P` of the base in an
  algebraic extension, computed at an arbitrary chosen place above `P` and zero when there is
  none. Without the Galois hypothesis the places above `P` need not share one ramification
  index; in a finite Galois extension they do
  (`TauCeti.Place.ramificationIdxIn_eq_ramificationIdx`).

* `TauCeti.Place.ord_algebraMap_restrict`: the defining property `ord_{P'} = e · ord_P` on `F`,
  and `TauCeti.Place.ramificationIdx_pos_and_ord_algebraMap_eq_of_integers_comap_eq` for the same
  scaling at any contracting place without assuming `F' / F` integral.
* `TauCeti.Place.ramificationIdx_eq_of_ringEquiv`: the ramification index is unchanged when the
  field below is replaced by an isomorphic copy with the same image in `F'`.
* `TauCeti.Place.restrict_eq_iff_integers_le`, `TauCeti.Place.restrict_eq_iff_forall_ord_pos`
  and `TauCeti.Place.restrict_eq_iff_exists_ord_eq`: the three characterizations of `P' ∣ P`
  (Stichtenoth, Proposition 3.1.4), by the containment of valuation rings, by the containment of
  maximal ideals, and by the scaling of the order functions. Together with
  `TauCeti.Place.restrict` they say that every place of `F'` lies over exactly one place of `F`.
* `TauCeti.Place.restrict_eq_iff_isEquiv_comap`: `P' ∣ P` exactly when the restricted valuation
  is equivalent to that of `P`.
* `TauCeti.Place.restrict_map_restrictScalars`: transport along an isomorphism over `F`
  preserves the place below.
* `TauCeti.Place.linearIndependent_mul_pow_of_linearIndependent_residue`: the independence
  statement carrying the fundamental inequality, together with the three ingredients of its
  proof — `TauCeti.Place.ord_sum_eq_zero_of_isUnit`,
  `TauCeti.Place.sum_ne_zero_of_linearIndependent_residue` and
  `TauCeti.Place.ramificationIdx_dvd_ord_sum_of_linearIndependent_residue` — and the
  ultrametric estimate `TauCeti.Place.sum_ne_zero_of_ord_eq_mul_add_natCast` with
  `TauCeti.Place.ord_sum_le_of_ord_eq_mul_add_natCast` that combines them.
* `TauCeti.Place.exists_sub_sum_mem_filtration`: expansion to finite order. If residues of
  `u i ∈ 𝒪_{P'}` span `F'_{P'}` over `F_P` and `t` is a prime element for `P'`, every function
  regular at `P'` agrees to order `n` with a combination of the `u i t ^ m`, `m < n`, whose
  coefficients are regular at `P`.
* `TauCeti.Place.ord_smul_of_restrict_eq`: `ord_P (c • z) = e(P ∣ P₁) · ord_{P₁} c + ord_P z`
  for `c` in the subfield `F₁` and `P` over the place `P₁` of `F₁`.
* `TauCeti.Place.linearIndependent_of_ord_neg_of_restrict_eq`: arbitrary families of functions
  of `F`, each regular at the other indexed places over `P₁`, are linearly independent over
  `F₁` if each has a pole at its own place, except that one distinguished nonzero function
  may have order zero at its place.
* `TauCeti.Place.ramificationIdx_mul_relativeDegree_le_finrank`: `e(P' ∣ P) · f(P' ∣ P) ≤
  [F' : F]`, with `TauCeti.Place.ramificationIdx_le_finrank` and
  `TauCeti.Place.relativeDegree_le_finrank` its two halves (Stichtenoth, Corollary 3.1.12).
* `TauCeti.Place.linearIndependent_pow_fin_ramificationIdx`: the first `e(P' ∣ P)` powers of
  a uniformizer at `P'` are linearly independent over `F`.
* `TauCeti.Place.isAlgebraic_residueField_restrict`: the residue extension of an integral
  extension of places is algebraic.
* `TauCeti.Place.finiteDimensional_residueField_restrict`: the relative degree is finite, so it
  is not the junk value of `Module.finrank`; `TauCeti.Place.one_le_relativeDegree` and
  `TauCeti.Place.ramificationIdx_pos` are the matching lower bounds.
* `TauCeti.Place.finrank_mul_degree_eq_relativeDegree_mul_degree_restrict`:
  `[k' : k] · deg P' = f(P' ∣ P) · deg P`, the comparison of the degrees of `P'` and of the place
  it lies over.
* `TauCeti.Place.isSeparable_residueField_of_isSeparable_restrict`: residue fields separable over
  the constants stay separable over the enlarged constants when the residue extension is
  separable.
* `TauCeti.Place.linearIndependent_algebraMap_residueField_of_isPurelyInseparable`: for purely
  inseparable `k' / k`, a residue field separable over `k` stays linearly disjoint from `k'`.
* `TauCeti.Place.linearIndependent_algebraMap_constants_of_isPurelyInseparable`: the same linear
  disjointness, read the other way: constants independent over `k` stay independent over `F_P`.
* `TauCeti.Place.residueFieldMulMap`: the multiplication map `F_P ⊗[k] k' → F'_{P'}`, surjective
  exactly when the constants span `F'_{P'}` over `F_P`
  (`TauCeti.Place.residueFieldMulMap_surjective_iff`) and injective for purely inseparable `k' / k`
  at a place with residue field separable over `k`
  (`TauCeti.Place.residueFieldMulMap_injective_of_isPurelyInseparable`).
* `TauCeti.Place.degree_restrict_le_degree_of_isPurelyInseparable`: for purely inseparable
  `k' / k`, a place with residue field separable over `k` has degree at most that of any place
  above it.
* `TauCeti.Place.algebraMap_residueField_algebraMap`: the two routes from `k` into `F'_{P'}`,
  through `F_P` and through `k'`, agree.
* `TauCeti.Place.not_isSeparable_residueField_of_degree_eq_one`: over a place of degree one, the
  residue extension is not separable once the constants `k'` contain a purely inseparable element
  outside `k`.
* `TauCeti.Place.isSeparable_residueField_iff_of_degree_eq_one`: at a rational place over a
  rational place, the residue extension is separable exactly when the constant extension is.
* `TauCeti.Place.isFractionRing_integralClosure`,
  `TauCeti.Place.isLocalization_integralClosure`,
  `TauCeti.Place.isDedekindDomain_integralClosure`,
  `TauCeti.Place.moduleFinite_integralClosure`, and
  `TauCeti.Place.isSeparable_fractionRing_integralClosure`: the fraction-field, localization,
  Dedekind, finiteness, and separability properties of the local integral closure `𝒪'_P`.
* `TauCeti.Place.isIntegral_algebraMap_iff_mem_integers`: the local integral closure `𝒪'_P`
  contracts to `𝒪_P`.
* `TauCeti.Place.algebraMap_mem_integralClosure` and
  `TauCeti.Place.algebraConstantsIntegralClosure`: for `k' / k` integral, the constants `k'` lie in
  `𝒪'_P`, which makes `𝒪'_P` a `k'`-algebra.

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section III.1.
-/

public section

open IsDedekindDomain

open scoped WithZero
open scoped nonZeroDivisors TensorProduct

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

namespace TauCeti

namespace Place

universe u u' v v'

variable {k : Type u} {k' : Type u'} {F : Type v} {F' : Type v'}
variable [Field k] [Field F] [Algebra k F]

section LocalModel

variable (F') (P : Place k F)

section

variable [Semiring F'] [Algebra F F']

/-- An `F`-algebra is torsion-free over the valuation ring of a place of `F / k`. -/
instance isTorsionFree_integersExtension : Module.IsTorsionFree (P.integers) F' :=
  Module.IsTorsionFree.trans F

end

variable [Ring F'] [Algebra F F'] [Nontrivial F']

end LocalModel

variable [Field k'] [Field F']
variable [Algebra k k'] [Algebra k' F'] [Algebra F F'] [Algebra k F']
variable [IsScalarTower k k' F'] [IsScalarTower k F F']

section LocalIntegralClosure

variable (F') (P : Place k F)

variable [FiniteDimensional F F']

omit [Field k'] [Algebra k k'] [Algebra k' F'] [Algebra k F'] [IsScalarTower k k' F']
  [IsScalarTower k F F'] in
/-- The local model `𝒪'_P` — the integral closure of `𝒪_P` in `F'` — has fraction field `F'`. -/
instance isFractionRing_integralClosure :
    IsFractionRing (integralClosure (P.integers) F') F' :=
  IsIntegralClosure.isFractionRing_of_finite_extension (P.integers) F F' _


variable [Algebra.IsSeparable F F']

omit [Field k'] [Algebra k k'] [Algebra k' F'] [Algebra k F'] [IsScalarTower k k' F']
  [IsScalarTower k F F'] in
/-- The local model `𝒪'_P` is a Dedekind domain. -/
instance isDedekindDomain_integralClosure :
    IsDedekindDomain (integralClosure (P.integers) F') :=
  integralClosure.isDedekindDomain (A := P.integers) (K := F) (L := F')

omit [Field k'] [Algebra k k'] [Algebra k' F'] [Algebra k F'] [IsScalarTower k k' F']
  [IsScalarTower k F F'] in
/-- The local model `𝒪'_P` is module-finite over `𝒪_P`. -/
instance moduleFinite_integralClosure :
    Module.Finite (P.integers) (integralClosure (P.integers) F') :=
  IsIntegralClosure.finite (A := P.integers) (K := F) (L := F') _

omit [Field k'] [Algebra k k'] [Algebra k' F'] [Algebra k F'] [IsScalarTower k k' F']
  [IsScalarTower k F F'] in
/-- Separability of `F' / F`, transported to the canonical fraction fields used by the
integral-closure API. -/
instance isSeparable_fractionRing_integralClosure :
    Algebra.IsSeparable (FractionRing (P.integers))
      (FractionRing (integralClosure (P.integers) F')) := by
  refine Algebra.IsSeparable.of_equiv_equiv (FractionRing.algEquiv (P.integers) F).symm.toRingEquiv
    (FractionRing.algEquiv (integralClosure (P.integers) F') F').symm.toRingEquiv ?_
  apply IsLocalization.ringHom_ext (P.integers)⁰
  ext a
  simp only [RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe, AlgEquiv.coe_ringEquiv,
    AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
  rw [IsScalarTower.algebraMap_apply (P.integers) (integralClosure (P.integers) F') F',
    AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]

end LocalIntegralClosure

section IntegralConstants

variable (P : Place k F) [Algebra.IsIntegral k k']

/-- **The constants `k'` lie in the local model** `𝒪'_P`, the integral closure of `𝒪_P` in `F'`:
they are integral over `k ⊆ 𝒪_P`. -/
theorem algebraMap_mem_integralClosure (c : k') :
    algebraMap k' F' c ∈ integralClosure P.integers F' :=
  -- The scalar tower `k → 𝒪_P → F'` under `TauCeti.Place.algebraIntegersExtension`.
  have : IsScalarTower k P.integers F' := .of_algebraMap_eq fun c ↦ by
    rw [IsScalarTower.algebraMap_apply P.integers F F',
      ← IsScalarTower.algebraMap_apply k P.integers F, ← IsScalarTower.algebraMap_apply k F F']
  (IsIntegral.algebraMap (Algebra.IsIntegral.isIntegral (R := k) c)).tower_top

/-- The constants `k'` act on the local model `𝒪'_P`, through `F'`.

This is not a global instance. Install it where the `k'`-structure of `𝒪'_P` is needed, together
with `TauCeti.Place.isScalarTower_constants_integralClosure`. -/
@[instance_reducible]
noncomputable def algebraConstantsIntegralClosure :
    Algebra k' (integralClosure P.integers F') :=
  ((algebraMap k' F').codRestrict _ (algebraMap_mem_integralClosure P)).toAlgebra

/-- The action `TauCeti.Place.algebraConstantsIntegralClosure` of `k'` on `𝒪'_P` is compatible with
the inclusion into `F'`. -/
theorem isScalarTower_constants_integralClosure :
    letI := algebraConstantsIntegralClosure (k' := k') (F' := F') P
    IsScalarTower k' (integralClosure P.integers F') F' :=
  letI := algebraConstantsIntegralClosure (k' := k') (F' := F') P
  .of_algebraMap_eq fun _ ↦ by
    rw [Subalgebra.algebraMap_apply, RingHom.algebraMap_toAlgebra, RingHom.codRestrict_apply]

end IntegralConstants

section Constants

variable (k k' F') [Algebra.IsIntegral k k']

/-- **Enlarging an algebraic constant field does not change the places**: a valuation of `F'` is
trivial on `k` exactly when it is trivial on `k'`, because every nonzero element of `k'` is
algebraic over `k` and every nonzero element of `k` is one of `k'`.  So the places of `F' / k` and
the places of `F' / k'` are the same, with the same valuations. -/
def constantsEquiv : Place k F' ≃ Place k' F' where
  toFun Q :=
    { valuation := Q.valuation
      valuation_surjective := Q.valuation_surjective
      isTrivialOn := ⟨fun c hc ↦ Q.valuation_eq_one_of_isAlgebraic
        (IsIntegral.algebraMap (Algebra.IsIntegral.isIntegral (R := k) c)).isAlgebraic
        fun h ↦ hc ((algebraMap k' F').injective (by rw [h, map_zero]))⟩ }
  invFun Q :=
    { valuation := Q.valuation
      valuation_surjective := Q.valuation_surjective
      isTrivialOn := ⟨fun c hc ↦ by
        rw [IsScalarTower.algebraMap_apply k k' F']
        exact Q.isTrivialOn.eq_one _ fun h ↦
          hc ((algebraMap k k').injective (by rw [h, map_zero]))⟩ }
  left_inv _ := rfl
  right_inv _ := rfl

variable {k k' F'}

end Constants

section Restrict

variable (k F) (P' : Place k' F')

/-- The valuation of `P'` restricted to `F` is nontrivial: an algebraic extension of a field
contained in a valuation ring is contained in that valuation ring, so a place of `F'` trivial on
`F` would have all of `F'` as its valuation ring. -/
private theorem ordIndex_comap_ne_zero [Algebra.IsIntegral F F'] :
    Valuation.ordIndex (P'.valuation.comap (algebraMap F F')) ≠ 0 :=
  haveI := Valuation.isNontrivial_of_surjective P'.valuation_surjective
  haveI := Valuation.isNontrivial_comap_algebraMap (K := F) P'.valuation
  Valuation.ordIndex_ne_zero_of_isNontrivial _

variable [Algebra.IsIntegral F F']

/-- **The place of `F / k` that a place of `F' / k'` lies over**: the normalization of the
restriction of its valuation to `F` (Stichtenoth, Definition 3.1.2). Every place of `F'` lies
over exactly one place of `F`; which place is characterized in
`TauCeti.Place.restrict_eq_iff_integers_le`. -/
noncomputable def restrict : Place k F where
  valuation := (P'.valuation.comap (algebraMap F F')).normalization
  valuation_surjective :=
    Valuation.normalization_surjective _ (ordIndex_comap_ne_zero F P')
  isTrivialOn := by
    have : P'.valuation.IsTrivialOn k := ⟨fun c hc ↦ by
      rw [IsScalarTower.algebraMap_apply k k' F']
      exact P'.isTrivialOn.eq_one _ ((map_ne_zero (algebraMap k k')).mpr hc)⟩
    have : (P'.valuation.comap (algebraMap F F')).IsTrivialOn k :=
      Valuation.IsTrivialOn.comap P'.valuation (IsScalarTower.toAlgHom k F F')
    exact Valuation.IsTrivialOn.normalization _

/-- **The ramification index** `e(P' ∣ P)` of a place `P'` of `F' / k'` over the place `P` of
`F / k` it lies over: the factor by which the order function at `P'` scales the order function
at `P` (Stichtenoth, Definition 3.1.5). -/
noncomputable def ramificationIdx : ℕ :=
  Valuation.ordIndex (P'.valuation.comap (algebraMap F F'))

omit [Algebra.IsIntegral F F'] in
/-- The ramification index is the order index of the restricted valuation. -/
lemma ramificationIdx_def :
    ramificationIdx F P' = Valuation.ordIndex (P'.valuation.comap (algebraMap F F')) := by
  rw [ramificationIdx]

/-- The ramification index of a restricted place is positive. -/
theorem ramificationIdx_pos : 0 < ramificationIdx F P' :=
  Nat.pos_of_ne_zero (ordIndex_comap_ne_zero F P')

private theorem valuation_restrict :
    (P'.restrict k F).valuation = (P'.valuation.comap (algebraMap F F')).normalization := (rfl)

/-- **The defining property of the ramification index** (Stichtenoth, Definition 3.1.5): on `F`
the order function at `P'` is `e(P' ∣ P)` times the order function at `P`. -/
theorem ord_algebraMap_restrict (f : F) :
    P'.ord (algebraMap F F' f) = ramificationIdx F P' * (P'.restrict k F).ord f := by
  simpa only [Valuation.ord_comap, ← valuation_restrict k F P', ord_valuation,
    ramificationIdx_def, mul_comm] using
    (Valuation.ord_normalization_mul_ordIndex (P'.valuation.comap (algebraMap F F')) f).symm


/-- A function of `F` has a zero at a place of `F'` exactly when it has a zero at the restriction
of that place, because the ramification index is a positive factor. -/
theorem ord_algebraMap_pos_iff (f : F) :
    0 < P'.ord (algebraMap F F' f) ↔ 0 < (P'.restrict k F).ord f := by
  have he : (0 : ℤ) < ramificationIdx F P' := mod_cast ramificationIdx_pos F P'
  rw [ord_algebraMap_restrict k F P' f]
  exact mul_pos_iff_of_pos_left he

/-- An element of `F` is integral at the restriction exactly when it is integral at `P'`. -/
theorem mem_integers_restrict_iff (f : F) :
    f ∈ (P'.restrict k F).integers ↔ algebraMap F F' f ∈ P'.integers := by
  rw [mem_integers_iff_ord_nonneg, mem_integers_iff_ord_nonneg, ord_algebraMap_restrict k F P' f]
  exact ⟨fun h ↦ mul_nonneg (by positivity) h,
    fun h ↦ nonneg_of_mul_nonneg_right h (by exact_mod_cast ramificationIdx_pos F P')⟩

/-- **`P' ∣ P` by valuation rings** (Stichtenoth, Proposition 3.1.4): the place of `F / k` that
`P'` lies over is the unique place whose valuation ring is carried into the valuation ring of
`P'`. -/
theorem restrict_eq_iff_integers_le (P : Place k F) :
    P'.restrict k F = P ↔ ∀ f ∈ P.integers, algebraMap F F' f ∈ P'.integers := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro rfl f hf
    exact (mem_integers_restrict_iff k F P' f).mp hf
  · refine (eq_of_integers_le (SetLike.le_def.mpr fun f hf ↦ ?_)).symm
    exact (mem_integers_restrict_iff k F P' f).mpr (h f hf)

/-- **`P' ∣ P` by valuations**: `P'` lies over `P` exactly when the restriction of its valuation
to `F` is equivalent to the valuation of `P`. The restriction need not be normalized, so an
equivalence, not an equality, is the right statement. -/
theorem restrict_eq_iff_isEquiv_comap (P : Place k F) :
    P'.restrict k F = P ↔ (P'.valuation.comap (algebraMap F F')).IsEquiv P.valuation := by
  rw [← valuation_isEquiv_iff, valuation_restrict]
  exact ⟨(Valuation.isEquiv_normalization _).symm.trans,
    (Valuation.isEquiv_normalization _).trans⟩

/-- The ramification index is the only positive scaling factor between the two order
functions. -/
theorem ramificationIdx_eq_of_forall_ord_eq {e : ℕ}
    (h : ∀ f : F, P'.ord (algebraMap F F' f) = e * (P'.restrict k F).ord f) :
    ramificationIdx F P' = e := by
  obtain ⟨f, hf⟩ := (P'.restrict k F).ord_surjective 1
  have h1 := h f
  rw [ord_algebraMap_restrict k F P' f, hf] at h1
  exact_mod_cast by omega

/-- **The local model `𝒪'_P` of `F' / k'` at `P'` consists of functions regular at `P'`**: its
elements are integral over `𝒪_P`, whose functions are regular at `P'`. -/
theorem algebraMap_mem_integers_of_mem_integralClosure
    (b : integralClosure ((P'.restrict k F).integers) F') :
    algebraMap (integralClosure ((P'.restrict k F).integers) F') F' b ∈ P'.integers := by
  rw [Subalgebra.algebraMap_eq]
  exact P'.mem_integers_of_isIntegral (R := ((P'.restrict k F).integers))
    (fun a ↦ (mem_integers_restrict_iff k F P' (a : F)).mp a.property) b.property

end Restrict

section RestrictMap

variable [Algebra.IsIntegral F F']

end RestrictMap

section ResidueField

variable (k F) (P' : Place k' F') [Algebra.IsIntegral F F']

/-- The valuation of the restricted place extends along `F → F'`; hence Mathlib's generic
valuation-extension API supplies the valuation-ring algebra map, its locality, and the induced
residue-field extension. -/
instance instHasExtensionValuation :
    Valuation.HasExtension (P'.restrict k F).valuation P'.valuation where
  val_isEquiv_comap := by
    rw [valuation_restrict]
    exact Valuation.isEquiv_normalization _

/-- The valuation ring of the restriction is carried into the valuation ring of `P'`, so the
latter is an algebra over the former. -/
noncomputable instance instAlgebraIntegers : Algebra (P'.restrict k F).integers P'.integers :=
  (((algebraMap F F').comp (algebraMap (P'.restrict k F).integers F)).codRestrict
    P'.integers fun x ↦ (mem_integers_restrict_iff k F P' (x : F)).mp x.property).toAlgebra

@[simp]
theorem coe_algebraMap_integers (x : (P'.restrict k F).integers) :
    ((algebraMap (P'.restrict k F).integers P'.integers x : P'.integers) : F') =
      algebraMap F F' (x : F) := (rfl)

section

end

/-- The valuation-ring algebra map is local, so it induces the residue-field extension used by
`relativeDegree`. -/
instance instIsLocalHomIntegers :
    IsLocalHom (algebraMap (P'.restrict k F).integers P'.integers) where
  map_nonunit a ha := by
    rw [(P'.restrict k F).isUnit_iff_valuation_eq_one]
    rw [P'.isUnit_iff_valuation_eq_one, coe_algebraMap_integers] at ha
    exact (Valuation.HasExtension.val_map_eq_one_iff _ _ _).mp ha

/-- The **relative degree** `f(P' ∣ P) = [F'_{P'} : F_P]` of a place `P'` of `F' / k'` over the
place `P` of `F / k` it lies over (Stichtenoth, Definition 3.1.5). -/
noncomputable def relativeDegree : ℕ :=
  Module.finrank (P'.restrict k F).ResidueField P'.ResidueField

/-- The relative degree is the finrank of the extension of residue fields. -/
theorem relativeDegree_def :
    relativeDegree k F P' = Module.finrank (P'.restrict k F).ResidueField P'.ResidueField := by
  rw [relativeDegree]

omit [Algebra k F'] [IsScalarTower k k' F'] in
/-- Through the constants `k'`, the valuation ring of `P'` is a `k`-algebra. This is not an
instance: for `k = k'` it would compete with the constant-field algebra of `P'`. Use it as a local
instance together with `isScalarTower_integersAlgebraBase` and
`isScalarTower_integers_restrict`. -/
noncomputable abbrev integersAlgebraBase : Algebra k P'.integers :=
  ((algebraMap k' P'.integers).comp (algebraMap k k')).toAlgebra

omit [Algebra k F'] [IsScalarTower k k' F'] in
/-- The `k`-algebra `integersAlgebraBase` on the valuation ring of `P'` factors through the
constants `k'`. -/
theorem isScalarTower_integersAlgebraBase :
    letI := integersAlgebraBase k P'
    IsScalarTower k k' P'.integers :=
  letI := integersAlgebraBase k P'
  .of_algebraMap_eq fun _ ↦ rfl

/-- The `k`-algebra `integersAlgebraBase` on the valuation ring of `P'` is compatible with the
valuation ring of the place below. -/
theorem isScalarTower_integers_restrict :
    letI := integersAlgebraBase k P'
    IsScalarTower k (P'.restrict k F).integers P'.integers := by
  let _ := integersAlgebraBase k P'
  have := isScalarTower_integersAlgebraBase k P'
  refine .of_algebraMap_eq fun c ↦ Subtype.ext ?_
  rw [coe_algebraMap_integers, coe_algebraMap_constants, ← IsScalarTower.algebraMap_apply k F F',
    IsScalarTower.algebraMap_apply k k' P'.integers, coe_algebraMap_constants,
    ← IsScalarTower.algebraMap_apply k k' F']

/-- **The degree of a place and the degree of the place below it** (Stichtenoth, Section III.1):
the residue field `F'_{P'}` sits in the two towers `k ⊆ k' ⊆ F'_{P'}` and `k ⊆ F_P ⊆ F'_{P'}`,
whose successive degrees are `[k' : k]`, `deg P'` and `deg P`, `f(P' ∣ P)`.  Comparing them gives
`[k' : k] · deg P' = f(P' ∣ P) · deg P`.

The factor `[k' : k]` is mandatory and the identity is stated cross-multiplied: when the constant
field grows, `deg P'` falls short of `f(P' ∣ P) · deg P` by exactly that factor. -/
theorem finrank_mul_degree_eq_relativeDegree_mul_degree_restrict :
    Module.finrank k k' * P'.degree = relativeDegree k F P' * (P'.restrict k F).degree := by
  -- The residue field of `P'` is a `k`-algebra through the constants `k'` of `F'`.
  let _ := integersAlgebraBase k P'
  have := isScalarTower_integersAlgebraBase k P'
  have := isScalarTower_integers_restrict k F P'
  rw [degree_eq_finrank, degree_eq_finrank, relativeDegree_def,
    Module.finrank_mul_finrank k k' P'.ResidueField,
    mul_comm (Module.finrank (P'.restrict k F).ResidueField P'.ResidueField),
    Module.finrank_mul_finrank k (P'.restrict k F).ResidueField P'.ResidueField]

end ResidueField

section ResidueConstants

variable [Algebra.IsIntegral F F']

end ResidueConstants

section Independence

variable (k F) (P' : Place k' F') [Algebra.IsIntegral F F']

/-- The valuation of a sum whose nonzero terms have pairwise distinct orders is the valuation of a
term of least order. -/
private theorem exists_valuation_sum_eq {e : ℕ} (A : Fin e → F')
    (hAord : ∀ j, A j ≠ 0 → ∃ m : ℤ, P'.ord (A j) = (e : ℤ) * m + (j : ℕ))
    {j₁ : Fin e} (hj₁ : A j₁ ≠ 0) :
    ∃ j₀, A j₀ ≠ 0 ∧ P'.ord (A j₀) ≤ P'.ord (A j₁) ∧
      P'.valuation (∑ j, A j) = P'.valuation (A j₀) := by
  classical
  set J : Finset (Fin e) := {j | A j ≠ 0} with hJdef
  have hJ : J.Nonempty := ⟨j₁, by simp [hJdef, hj₁]⟩
  obtain ⟨j₀, hj₀J, hj₀⟩ := J.exists_min_image (fun j ↦ P'.ord (A j)) hJ
  have hj₀A : A j₀ ≠ 0 := by simpa [hJdef] using hj₀J
  have hlt : ∀ j ∈ (Finset.univ : Finset (Fin e)) \ {j₀},
      P'.valuation (A j) < P'.valuation (A j₀) := by
    intro j hj
    simp only [Finset.mem_sdiff, Finset.mem_singleton] at hj
    by_cases hAj : A j = 0
    · rw [hAj, map_zero]
      exact pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hj₀A)
    · obtain ⟨m, hm⟩ := hAord j hAj
      obtain ⟨m₀, hm₀⟩ := hAord j₀ hj₀A
      have hne : P'.ord (A j) ≠ P'.ord (A j₀) := by
        rw [hm, hm₀]
        intro hcontra
        apply hj.2
        apply Fin.ext
        have hmod := congrArg (· % (e : ℤ)) hcontra
        simpa only [Int.mul_add_emod_self_left, ← Int.natCast_mod,
          Nat.mod_eq_of_lt j.isLt, Nat.mod_eq_of_lt j₀.isLt, Int.natCast_inj] using hmod
      have hge := hj₀ j (by simp [hJdef, hAj])
      apply (Valuation.ord_lt_ord_iff_valuation_gt P'.valuation
        (P'.valuation.ne_zero_iff.mpr hj₀A) (P'.valuation.ne_zero_iff.mpr hAj)).mp
      simpa only [Valuation.ord_def, ord_def] using lt_of_le_of_ne hge hne.symm
  exact ⟨j₀, hj₀A, hj₀ j₁ (by simp [hJdef, hj₁]),
    P'.valuation.map_sum_eq_of_lt (Finset.mem_univ j₀) hlt⟩

/-- **A sum whose nonzero terms have pairwise distinct orders is nonzero.** The hypothesis is the
form in which the distinctness is met in the extension theory: the order of `A j` is congruent to
`j` modulo `e`, so no two nonzero terms can cancel. -/
theorem sum_ne_zero_of_ord_eq_mul_add_natCast {e : ℕ} (A : Fin e → F')
    (hAord : ∀ j, A j ≠ 0 → ∃ m : ℤ, P'.ord (A j) = (e : ℤ) * m + (j : ℕ))
    {j₁ : Fin e} (hj₁ : A j₁ ≠ 0) : ∑ j, A j ≠ 0 := by
  obtain ⟨j₀, hj₀A, -, hval⟩ := exists_valuation_sum_eq P' A hAord hj₁
  intro hsum
  rw [hsum, map_zero] at hval
  exact (Valuation.ne_zero_iff _).mpr hj₀A hval.symm

/-- **The order of a sum whose nonzero terms have pairwise distinct orders is the least of them**;
in particular it is at most the order of any nonzero term. -/
theorem ord_sum_le_of_ord_eq_mul_add_natCast {e : ℕ} (A : Fin e → F')
    (hAord : ∀ j, A j ≠ 0 → ∃ m : ℤ, P'.ord (A j) = (e : ℤ) * m + (j : ℕ))
    {j₁ : Fin e} (hj₁ : A j₁ ≠ 0) : P'.ord (∑ j, A j) ≤ P'.ord (A j₁) := by
  obtain ⟨j₀, -, hle, hval⟩ := exists_valuation_sum_eq P' A hAord hj₁
  calc P'.ord (∑ j, A j) = P'.ord (A j₀) := by simp only [ord_def, hval]
    _ ≤ P'.ord (A j₁) := hle

/-- A combination of elements of `𝒪_{P'}` with coefficients in `𝒪_P`, one of them a unit, is a
unit at `P'` as soon as the residues of the elements are independent over the residue field of
`P`: its residue is the corresponding nontrivial combination of the residues. -/
private theorem ord_sum_eq_zero {ι : Type*} [Fintype ι] (s : ι → P'.integers)
    (hind : LinearIndependent (P'.restrict k F).ResidueField
      fun i ↦ IsLocalRing.residue P'.integers (s i))
    (b : ι → (P'.restrict k F).integers) {i₀ : ι} (hb₀ : IsUnit (b i₀)) :
    (∑ i, algebraMap F F' (b i : F) * (s i : F')) ≠ 0 ∧
      P'.ord (∑ i, algebraMap F F' (b i : F) * (s i : F')) = 0 := by
  classical
  set B : P'.integers := ∑ i, algebraMap _ P'.integers (b i) * s i with hB
  have hcoe : (B : F') = ∑ i, algebraMap F F' (b i : F) * (s i : F') := by
    rw [hB]
    push_cast
    simp
  have hres : IsLocalRing.residue P'.integers B =
      ∑ i, IsLocalRing.residue _ (b i) • IsLocalRing.residue P'.integers (s i) := by
    rw [hB, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, Algebra.smul_def, IsLocalRing.ResidueField.algebraMap_residue]
  have hne : IsLocalRing.residue P'.integers B ≠ 0 := by
    rw [hres]
    intro h
    have hz := Fintype.linearIndependent_iff.mp hind _ h i₀
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hz
    exact hz hb₀
  have hB0 : (B : F') ≠ 0 := fun h ↦ hne (by
    have hB_eq_zero : B = 0 := Subtype.ext h
    rw [hB_eq_zero, map_zero])
  have hunit : IsUnit B := by
    by_contra hu
    exact hne (by
      rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      exact hu)
  refine ⟨hcoe ▸ hB0, ?_⟩
  rw [← hcoe]
  exact (P'.isUnit_iff_ord_eq_zero hB0).mp hunit

/-- The order at `P'` of a nontrivial `F`-combination of elements of `𝒪_{P'}` with independent
residues is a multiple of the ramification index: dividing by the coefficient of least order
leaves a unit. -/
private theorem exists_ord_sum_eq_mul {ι : Type*} [Fintype ι] (s : ι → P'.integers)
    (hind : LinearIndependent (P'.restrict k F).ResidueField
      fun i ↦ IsLocalRing.residue P'.integers (s i))
    (c : ι → F) {i₁ : ι} (hi₁ : c i₁ ≠ 0) :
    (∑ i, algebraMap F F' (c i) * (s i : F')) ≠ 0 ∧
      ∃ m : ℤ, P'.ord (∑ i, algebraMap F F' (c i) * (s i : F')) = ramificationIdx F P' * m := by
  set P := P'.restrict k F
  obtain ⟨i₀, hd, hb⟩ := P.exists_ne_zero_forall_div_mem_integers c hi₁
  set b : ι → P.integers := fun i ↦ ⟨c i / c i₀, hb i⟩ with hbdef
  have hb₀ : IsUnit (b i₀) := by
    have hb_eq_one : b i₀ = 1 := Subtype.ext (by simp [hbdef, div_self hd])
    rw [hb_eq_one]
    exact isUnit_one
  have hsum : ∑ i, algebraMap F F' (c i) * (s i : F') =
      algebraMap F F' (c i₀) * ∑ i, algebraMap F F' (b i : F) * (s i : F') := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, ← map_mul]
    congr 2
    have hbi : ((b i : F)) = c i / c i₀ := rfl
    rw [hbi]
    field_simp
  obtain ⟨hne, hord⟩ := ord_sum_eq_zero k F P' s hind b hb₀
  have hd' : algebraMap F F' (c i₀) ≠ 0 := by simpa using hd
  refine ⟨by rw [hsum]; exact mul_ne_zero hd' hne, ⟨P.ord (c i₀), ?_⟩⟩
  rw [hsum, P'.ord_mul hd' hne, hord, add_zero, ord_algebraMap_restrict k F P' (c i₀)]

/-- A combination of elements of `𝒪_{P'}` with independent residues and coefficients in `𝒪_P`,
one of them a unit, has order zero at `P'` — that is, it is again a unit there. -/
theorem ord_sum_eq_zero_of_isUnit {ι : Type*} [Fintype ι] (s : ι → P'.integers)
    (hind : LinearIndependent (P'.restrict k F).ResidueField
      fun i ↦ IsLocalRing.residue P'.integers (s i))
    (b : ι → (P'.restrict k F).integers) {i₀ : ι} (hb₀ : IsUnit (b i₀)) :
    P'.ord (∑ i, algebraMap F F' (b i : F) * (s i : F')) = 0 :=
  (ord_sum_eq_zero k F P' s hind b hb₀).2

/-- A nontrivial `F`-combination of elements of `𝒪_{P'}` whose residues are independent over the
residue field of the place below is nonzero. -/
theorem sum_ne_zero_of_linearIndependent_residue {ι : Type*} [Fintype ι] (s : ι → P'.integers)
    (hind : LinearIndependent (P'.restrict k F).ResidueField
      fun i ↦ IsLocalRing.residue P'.integers (s i))
    (c : ι → F) {i₁ : ι} (hi₁ : c i₁ ≠ 0) :
    (∑ i, algebraMap F F' (c i) * (s i : F')) ≠ 0 :=
  (exists_ord_sum_eq_mul k F P' s hind c hi₁).1

/-- The order at `P'` of an `F`-combination of elements of `𝒪_{P'}` whose residues are independent
over the residue field of the place below is divisible by the ramification index, because such a
combination is a scalar in `F` times a unit at `P'`. -/
theorem ramificationIdx_dvd_ord_sum_of_linearIndependent_residue {ι : Type*} [Fintype ι]
    (s : ι → P'.integers)
    (hind : LinearIndependent (P'.restrict k F).ResidueField
      fun i ↦ IsLocalRing.residue P'.integers (s i))
    (c : ι → F) :
    (ramificationIdx F P' : ℤ) ∣ P'.ord (∑ i, algebraMap F F' (c i) * (s i : F')) := by
  classical
  by_cases hc : ∀ i, c i = 0
  · simp [hc]
  · obtain ⟨i₁, hi₁⟩ := not_forall.mp hc
    exact (exists_ord_sum_eq_mul k F P' s hind c hi₁).2

private theorem linearIndependent_mul_pow_of_linearIndependent_residue_finite {ι : Type*} [Finite ι]
    (s : ι → P'.integers)
    (hind : LinearIndependent (P'.restrict k F).ResidueField
      fun i ↦ IsLocalRing.residue P'.integers (s i))
    {t : F'} (ht : P'.ord t = 1) :
    LinearIndependent F fun p : ι × Fin (ramificationIdx F P') ↦ (s p.1 : F') * t ^ (p.2 : ℕ) := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht
  set e := ramificationIdx F P'
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hex
  rw [not_forall] at hex
  obtain ⟨⟨i₁, j₁⟩, hp₁⟩ := hex
  -- Group the relation by powers of the uniformizer; the blocks have distinct orders modulo `e`.
  set A : Fin e → F' := fun j ↦ ∑ i, algebraMap F F' (c (i, j)) * (s i : F') with hA
  have hkey : ∑ j : Fin e, A j * t ^ (j : ℕ) = 0 := by
    rw [Fintype.sum_prod_type] at hc
    have hstep : ∀ j : Fin e, A j * t ^ (j : ℕ) = ∑ i, c (i, j) • ((s i : F') * t ^ (j : ℕ)) := by
      intro j
      rw [hA, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Algebra.smul_def, mul_assoc]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    simpa using hc
  have hAord : ∀ j : Fin e, A j ≠ 0 → ∃ m : ℤ, P'.ord (A j) = (e : ℤ) * m := by
    intro j hj
    by_cases hall : ∀ i, c (i, j) = 0
    · exact absurd (by simp [hA, hall]) hj
    · obtain ⟨i, hi⟩ := not_forall.mp hall
      exact (exists_ord_sum_eq_mul k F P' s hind (fun i ↦ c (i, j)) hi).2
  have hTord : ∀ j : Fin e, A j * t ^ (j : ℕ) ≠ 0 →
      ∃ m : ℤ, P'.ord (A j * t ^ (j : ℕ)) = (e : ℤ) * m + (j : ℕ) := by
    intro j hj
    have hAj : A j ≠ 0 := fun h ↦ hj (by simp [h])
    obtain ⟨m, hm⟩ := hAord j hAj
    exact ⟨m, by rw [P'.ord_mul hAj (pow_ne_zero _ ht0), P'.ord_pow, ht, hm, mul_one]⟩
  have hA₁ : A j₁ ≠ 0 :=
    (exists_ord_sum_eq_mul k F P' s hind (fun i ↦ c (i, j₁)) (i₁ := i₁) hp₁).1
  exact (sum_ne_zero_of_ord_eq_mul_add_natCast P' (fun j ↦ A j * t ^ (j : ℕ)) hTord
    (mul_ne_zero hA₁ (pow_ne_zero _ ht0))) hkey

/-- **The independence statement behind the fundamental inequality** (Stichtenoth,
Theorem 3.1.11): if the residues at `P'` of a family of elements of `𝒪_{P'}` are independent
over the residue field of the place `P` below, and `t` is a prime element for `P'`, then the
products of those elements with `t ^ j` for `0 ≤ j < e(P' ∣ P)` are independent over `F`. The
reason is that the order at `P'` of an `F`-combination of the given elements is a multiple of
`e(P' ∣ P)`, so the `e(P' ∣ P)` blocks have pairwise distinct orders. -/
theorem linearIndependent_mul_pow_of_linearIndependent_residue {ι : Type*}
    (s : ι → P'.integers)
    (hind : LinearIndependent (P'.restrict k F).ResidueField
      fun i ↦ IsLocalRing.residue P'.integers (s i))
    {t : F'} (ht : P'.ord t = 1) :
    LinearIndependent F fun p : ι × Fin (ramificationIdx F P') ↦ (s p.1 : F') * t ^ (p.2 : ℕ) := by
  classical
  -- A finite subfamily of products uses only finitely many elements of the residue family.
  rw [linearIndependent_iff_finset_linearIndependent]
  intro S
  let I := S.image Prod.fst
  have hI := linearIndependent_mul_pow_of_linearIndependent_residue_finite k F P'
    (fun i : I ↦ s i) (hind.comp Subtype.val Subtype.val_injective) ht
  let f : S → I × Fin (ramificationIdx F P') :=
    fun p ↦ (⟨p.val.1, Finset.mem_image_of_mem Prod.fst p.property⟩, p.val.2)
  exact hI.comp f fun p q h ↦ Subtype.ext <|
    congrArg (fun x : I × Fin (ramificationIdx F P') ↦ (x.1.val, x.2)) h

end Independence

section IndependenceOverPlace

variable {k F₁ F : Type*} [Field k] [Field F₁] [Field F]
variable [Algebra k F₁] [Algebra k F] [Algebra F₁ F] [IsScalarTower k F₁ F]
variable [Algebra.IsIntegral F₁ F]

end IndependenceOverPlace

section RamificationIdxBound

variable (F) (P' : Place k' F')

/-- The first `e(P' | P)` powers of a uniformizer at `P'` are linearly independent over the
field below. -/
theorem linearIndependent_pow_fin_ramificationIdx {t : F'} (ht : P'.ord t = 1) :
    LinearIndependent F fun j : Fin (ramificationIdx F P') ↦ t ^ (j : ℕ) := by
  classical
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht
  set e := ramificationIdx F P' with he
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hex
  rw [not_forall] at hex
  obtain ⟨j₁, hj₁⟩ := hex
  set A : Fin e → F' := fun j ↦ algebraMap F F' (c j) * t ^ (j : ℕ) with hA
  have hsum : ∑ j, A j = 0 := by
    simpa only [hA, Algebra.smul_def] using hc
  have hAord : ∀ j : Fin e, A j ≠ 0 →
      ∃ m : ℤ, P'.ord (A j) = (e : ℤ) * m + (j : ℕ) := by
    intro j hj
    have hjc : c j ≠ 0 := fun h ↦ hj (by simp [hA, h])
    obtain ⟨m, hm⟩ := Valuation.ordIndex_dvd_ord
      (P'.valuation.comap (algebraMap F F')) (c j)
    have hmap : algebraMap F F' (c j) ≠ 0 := by simpa using hjc
    refine ⟨m, ?_⟩
    rw [hA, P'.ord_mul hmap (pow_ne_zero _ ht0), P'.ord_pow, ht, mul_one,
      ← ord_valuation, ← Valuation.ord_comap, hm, ← ramificationIdx_def, ← he]
  have hA₁ : A j₁ ≠ 0 := by simp [hA, hj₁, ht0]
  exact (sum_ne_zero_of_ord_eq_mul_add_natCast P' A hAord hA₁) hsum

variable [FiniteDimensional F F']

/-- The ramification index of a place is at most the degree of the field extension. -/
theorem ramificationIdx_le_finrank : ramificationIdx F P' ≤ Module.finrank F F' := by
  obtain ⟨t, ht⟩ := P'.exists_isUniformizer
  rw [P'.isUniformizer_iff_ord_eq_one] at ht
  simpa using (linearIndependent_pow_fin_ramificationIdx F P' ht).fintype_card_le_finrank

end RamificationIdxBound

section Bound

variable (k F) (P' : Place k' F') [FiniteDimensional F F']

private theorem rank_residueField_le :
    Module.rank (P'.restrict k F).ResidueField P'.ResidueField ≤
      (Module.finrank F F' / ramificationIdx F P' : ℕ) := by
  classical
  obtain ⟨t, ht⟩ := P'.exists_isUniformizer
  rw [P'.isUniformizer_iff_ord_eq_one] at ht
  refine rank_le fun S hS ↦ ?_
  choose y hy using fun x : S ↦
    IsLocalRing.residue_surjective (R := P'.integers) (x : P'.ResidueField)
  have hind : LinearIndependent (P'.restrict k F).ResidueField
      fun x : S ↦ IsLocalRing.residue P'.integers (y x) := by
    simpa only [hy] using hS
  have hcard := (linearIndependent_mul_pow_of_linearIndependent_residue k F P' y hind
    ht).fintype_card_le_finrank
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at hcard
  exact (Nat.le_div_iff_mul_le (ramificationIdx_pos F P')).mpr hcard

/-- The residue field of a place is finite over the residue field of the place below it. -/
instance finiteDimensional_residueField_restrict :
    FiniteDimensional (P'.restrict k F).ResidueField P'.ResidueField :=
  Module.rank_lt_aleph0_iff.mp
    (lt_of_le_of_lt (rank_residueField_le k F P') (Cardinal.natCast_lt_aleph0))

/-- The relative degree is positive because a residue field extension is nontrivial. -/
theorem one_le_relativeDegree : 1 ≤ relativeDegree k F P' :=
  Module.finrank_pos

end Bound

section Self

variable {k F : Type*} [Field k] [Field F] [Algebra k F] (P : Place k F)

end Self

section RamificationIdxIn

variable [Algebra.IsIntegral F F']

end RamificationIdxIn

end Place

end TauCeti
