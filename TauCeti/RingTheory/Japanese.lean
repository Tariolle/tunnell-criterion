/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.Etale.Basic
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.Field.Shrink
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.FractionalIdeal.Operations
import Mathlib.RingTheory.Finiteness.Small
import Mathlib.RingTheory.Localization.BaseChange
import TauCeti.Algebra.Module.LocalizedModule.Submodule
import TauCeti.FieldTheory.AlgebraicClosure
import TauCeti.FieldTheory.Normal.FixedField
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.RingTheory.Ideal.GoingUp
import TauCeti.RingTheory.IntegralClosure.Transfer
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Localization.Defs
import Mathlib.GroupTheory.MonoidLocalization.Basic
import TauCeti.RingTheory.Localization.Integral
import TauCeti.RingTheory.Ideal.GoingUp
public import Backport.Patch.Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Endomorphism
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Backport.Patch.Mathlib.RingTheory.FractionalIdeal.Basic
public import Backport.Patch.Mathlib.RingTheory.Localization.NumDen
public import Backport.Patch.Mathlib.RingTheory.Trace.Basic
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
A domain `R` with fraction field `K` is *N-1* if its integral closure in `K` is a finite
`R`-module, and *Japanese* (or *N-2*) if its integral closure in every finite extension `L` of
`K` is a finite `R`-module, inseparable extensions included (Stacks, Definition 10.161.1 (032F)).
These finiteness conditions are the input of finite normalization: they are what makes the
normalization of an integral scheme in a finite extension of its function field a finite
morphism, and Nagata rings, the Noetherian rings all of whose prime quotients are Japanese, are
defined from them.

For a Noetherian integrally closed domain, finiteness of the integral closure in a *separable*
extension is classical (Mathlib's `IsIntegralClosure.finite`, by the trace form). Inseparable
extensions are where Japanese rings differ from N-1 rings; when the fraction field is perfect, as
in characteristic zero, there are none, and the two notions agree for Noetherian domains. In
general a finite extension sits inside a normal one, which is separable over a purely inseparable
extension of the fraction field, so for Noetherian domains only the purely inseparable extensions
need to be tested.

* `TauCeti.Ring.IsN1 R`: the domain `R` is N-1.
* `TauCeti.Ring.IsJapanese R`: the domain `R` is Japanese (N-2).
* `TauCeti.Ring.IsJapanese.finite_integralClosure` and
  `TauCeti.Ring.IsJapanese.finite_of_isIntegralClosure`: the defining property of a Japanese ring
  for an arbitrary model `K` of its fraction field, a finitely generated (possibly transcendental)
  field extension `L` of `K`, and any integral closure `C` of `R` in `L`.
* `TauCeti.Ring.IsN1.of_isIntegrallyClosed`: an integrally closed ring is N-1.
* `TauCeti.Ring.IsJapanese.of_field`: a field is Japanese.
* `TauCeti.Ring.IsJapanese.of_isIntegrallyClosed`: a Noetherian integrally closed domain with
  perfect fraction field (for instance of characteristic zero, such as `ℤ` or the ring of integers
  of a number field) is Japanese.
* `TauCeti.Ring.IsJapanese.of_finite`: a domain that is a finite extension of a Japanese domain
  is Japanese (Stacks, Lemma 10.161.5 (032I), finite case); in particular being Japanese is
  invariant under ring isomorphisms (`RingEquiv.isJapanese`).
* `TauCeti.Ring.isN1_of_isLocalization`, `TauCeti.Ring.isJapanese_of_isLocalization`: a
  localization of an N-1, respectively Japanese, domain is N-1, respectively Japanese (Stacks,
  Lemma 10.161.3 (032G)).
* `TauCeti.Ring.IsN1.exists_isIntegrallyClosed_localization_away`: an N-1 domain becomes
  integrally closed after inverting a single nonzero element, so the normal locus of its spectrum
  contains a nonempty open.
* `TauCeti.Ring.isN1_iff_exists_isIntegrallyClosed_localization_away_and_isN1_localization_atPrime`:
  the N-1 local criterion, a Noetherian domain is N-1 if and only if it becomes integrally closed
  after inverting a single nonzero element and its localizations at maximal ideals are N-1
  (Stacks, Lemma 10.161.15 (0333)). The substantive direction is
  `TauCeti.Ring.IsN1.of_isIntegrallyClosed_localization_away_of_isN1_localization_atPrime`.
* `TauCeti.Ring.IsN1.of_span_eq_top`, `TauCeti.Ring.IsJapanese.of_span_eq_top`: being N-1,
  respectively Japanese, is local on `Spec R`: a domain is N-1, respectively Japanese, as soon as
  its localizations `R_{f_i}` are, for elements `f_i` generating the unit ideal (Stacks,
  Lemma 10.161.6 (032J)).
* `TauCeti.Ring.finite_integralClosure_of_isSeparable`: for a Noetherian domain whose integral
  closure in a finite extension `M` of the fraction field is finite, the integral closure in every
  finite separable extension of `M` is finite (Stacks, Lemma 10.161.8 (032L), applied to the
  normalization); for `M` the fraction field this covers every Noetherian N-1 domain.
* `TauCeti.Ring.finite_integralClosure_of_etale`: the integral closure of a Noetherian N-1 domain
  in a finite étale algebra over its fraction field, a finite product of finite separable
  extensions, is finite.
* `TauCeti.Ring.finite_integralClosure_of_isTorsionFree_of_etale`: the integral closure of a
  Noetherian N-1 domain in a torsion-free algebra whose generic fibre is finite étale is finite.
* `TauCeti.Ring.isJapanese_iff_isN1`: a Noetherian domain with perfect fraction field is Japanese
  if and only if it is N-1 (Stacks, Lemma 10.161.11 (032M), in characteristic zero).
* `TauCeti.Ring.isJapanese_iff_isPurelyInseparable`: a Noetherian domain is Japanese if and only
  if its integral closure in every finite purely inseparable extension of the fraction field is
  finite (Stacks, Lemma 10.161.12 (032N)); `TauCeti.Ring.IsJapanese.of_isPurelyInseparable` is
  the criterion for an arbitrary model of the fraction field, and
  `TauCeti.Ring.IsJapanese.of_forall_exists_dual_ne_zero` tests it via separating linear forms.

As in Stacks, the definition of `IsJapanese R` quantifies over the finite extensions `L` of
`FractionRing R` lying in the universe of `R`. Every finite extension of a fraction field of `R`
is isomorphic to one of these, so `IsJapanese.finite_integralClosure` gives the property for
every fraction field and every universe.

* [Stacks Project, Section 10.161 (0BI1)](https://stacks.math.columbia.edu/tag/0BI1)
* S. Bosch, U. Güntzer, and R. Remmert, *Non-Archimedean Analysis*, §4.1, Lemma 3.
* The proof of `TauCeti.Ring.finite_integralClosure_of_etale` through the field factors follows
  T. Dupuy, T. Tucker and Z. Wang,
  [pcfawd-formalization](https://github.com/tdupu/pcfawd-formalization) at commit
  `9a20b3f351446d64e6015d704198bc71c7002008` (Apache-2.0),
  `lean/Pcf/Stacks/Purity/FiniteNormalModel.lean`, where the base is integrally closed
  (`finiteEtaleAlgebra_integralClosure_finite`).
-/

public section

universe u v w

namespace TauCeti.Ring

open Module

/-- A domain `R` is *Japanese* (or *N-2*) if for every finite extension `L` of its fraction field,
the integral closure of `R` in `L` is a finite `R`-module; inseparable extensions are included.
Stacks, Definition 10.161.1 (032F). See `IsJapanese.finite_integralClosure` for an arbitrary model
of the fraction field and an extension in an arbitrary universe. -/
class IsJapanese (R : Type u) [CommRing R] [IsDomain R] : Prop where
  finite_integralClosure_fractionRing (L : Type u) [Field L] [Algebra R L]
    [Algebra (FractionRing R) L] [IsScalarTower R (FractionRing R) L]
    [FiniteDimensional (FractionRing R) L] : Module.Finite R (integralClosure R L)

variable {R : Type u} [CommRing R]

namespace IsN1

end IsN1

namespace IsJapanese

variable [IsDomain R]

/-- The case of `finite_integralClosure` where `L` is a finite extension of `K`: the integral
closure of the Japanese domain `R` in `L` is a finite `R`-module. -/
private theorem finite_integralClosure_of_finiteDimensional [IsJapanese R] (K : Type v)
    (L : Type w) [Field K] [Field L] [Algebra R K] [IsFractionRing R K] [Algebra K L]
    [Algebra R L] [IsScalarTower R K L] [FiniteDimensional K L] :
    Module.Finite R (integralClosure R L) := by
  -- Replace `L` by an isomorphic copy `L'` in the universe of `R`, viewed as an extension of
  -- `FractionRing R` through the isomorphism `FractionRing R ≃ K`.
  let e : FractionRing R ≃ₐ[R] K := FractionRing.algEquiv R K
  have : Small.{u} K := small_of_surjective e.surjective
  have : Small.{u} L := Module.Finite.small K L
  let L' := Shrink.{u} L
  let : Algebra (FractionRing R) K := e.toRingHom.toAlgebra
  have : Module.Finite (FractionRing R) K := RingHom.Finite.of_surjective _ e.surjective
  let : Algebra (FractionRing R) L' :=
    ((algebraMap K L').comp (algebraMap (FractionRing R) K)).toAlgebra
  have htower : @IsScalarTower (FractionRing R) K L' Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    .of_algebraMap_eq' rfl
  -- The `R`- and `K`-algebra isomorphisms `Shrink.algEquiv` have the same underlying map.
  have : IsScalarTower R K L' := .of_algebraMap_eq fun r ↦ (Shrink.algEquiv R L).injective <| by
    rw [AlgEquiv.commutes, IsScalarTower.algebraMap_apply R K L]
    exact ((Shrink.algEquiv K L).commutes _).symm
  have : IsScalarTower R (FractionRing R) L' := .of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply R K L']
    exact congrArg (algebraMap K L') (e.commutes r).symm
  have hfin : @Module.Finite K L' _ _ Algebra.toModule :=
    Module.Finite.equiv (Shrink.algEquiv K L).symm.toLinearEquiv
  have : FiniteDimensional (FractionRing R) L' :=
    @Module.Finite.trans (FractionRing R) K L' _ _ Algebra.toModule _ Algebra.toModule
      Algebra.toModule htower inferInstance hfin
  have := finite_integralClosure_fractionRing (R := R) L'
  exact .equiv (Shrink.algEquiv R L).mapIntegralClosure.toLinearEquiv

/-- The defining property of a Japanese domain `R`, for an arbitrary model `K` of the fraction
field and a finitely generated field extension `L` of `K`, transcendental or not, in an arbitrary
universe: the integral closure of `R` in `L` is a finite `R`-module. -/
theorem finite_integralClosure [IsJapanese R] (K : Type v) (L : Type w)
    [Field K] [Field L] [Algebra R K] [IsFractionRing R K] [Algebra K L] [Algebra R L]
    [IsScalarTower R K L] [Algebra.EssFiniteType K L] :
    Module.Finite R (integralClosure R L) := by
  -- The elements of `L` integral over `R` are algebraic over `K`, so they lie in the relative
  -- algebraic closure of `K` in `L`, a finite extension of `K`.
  have := finite_integralClosure_of_finiteDimensional (R := R) K (algebraicClosure K L)
  let i : algebraicClosure K L →ₐ[R] L := (algebraicClosure K L).val.restrictScalars R
  refine .of_surjective i.mapIntegralClosure.toLinearMap fun ⟨y, hy⟩ ↦ ?_
  have hyA : y ∈ algebraicClosure K L := mem_algebraicClosure_iff'.mpr (hy.tower_top (A := K))
  exact ⟨⟨⟨y, hyA⟩, (isIntegral_algHom_iff i Subtype.val_injective).mp hy⟩, rfl⟩

/-- A domain `R` is Japanese as soon as its integral closure in every finite extension of some
model `K` of its fraction field, in the universe of `R`, is a finite `R`-module. -/
theorem of_finite_integralClosure (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K]
    (h : ∀ (L : Type u) [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
      [FiniteDimensional K L], Module.Finite R (integralClosure R L)) : IsJapanese R := by
  refine ⟨fun L _ _ _ _ _ ↦ ?_⟩
  let e : K ≃ₐ[R] FractionRing R := (FractionRing.algEquiv R K).symm
  let : Algebra K L := ((algebraMap (FractionRing R) L).comp e.toRingHom).toAlgebra
  have : IsScalarTower R K L := .of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply R (FractionRing R) L]
    exact congrArg (algebraMap (FractionRing R) L) (e.commutes r).symm
  let : Algebra K (FractionRing R) := e.toRingHom.toAlgebra
  have : IsScalarTower K (FractionRing R) L := .of_algebraMap_eq' rfl
  have : Module.Finite K (FractionRing R) := RingHom.Finite.of_surjective _ e.surjective
  have : FiniteDimensional K L := Module.Finite.trans (FractionRing R) L
  exact h L

/-- A field is Japanese: its integral closure in a finite extension is the whole extension, which
is finite-dimensional. -/
instance of_field (k : Type u) [Field k] : IsJapanese k := by
  refine ⟨fun L _ _ _ _ _ ↦ ?_⟩
  have : Module.Finite k (FractionRing k) := .equiv (FractionRing.algEquiv k k).symm.toLinearEquiv
  have : Module.Finite k L := .trans (FractionRing k) L
  have : IsNoetherian k L := IsNoetherian.iff_fg.mpr ‹_›
  exact .of_injective (integralClosure k L).val.toLinearMap Subtype.val_injective

variable (R) in
/-- A domain `S` that is a finite extension of a Japanese domain `R` is Japanese, with no
Noetherian hypothesis. Stacks, Lemma 10.161.5 (032I), for finite extensions. -/
theorem of_finite (S : Type v) [CommRing S] [IsDomain S] [Algebra R S] [FaithfulSMul R S]
    [Module.Finite R S] [IsJapanese R] : IsJapanese S := by
  refine of_finite_integralClosure (FractionRing S) fun L _ _ _ _ _ ↦ ?_
  -- A finite extension `L` of the fraction field of `S` is a finite extension of the fraction
  -- field of `R`, and the integral closure of `S` in `L` is that of `R`, which is finite over `R`
  -- and hence over `S`. First view `L` as an extension of `FractionRing R`.
  let : Algebra (FractionRing R) (FractionRing S) := FractionRing.liftAlgebra R (FractionRing S)
  let : Algebra R L := ((algebraMap S L).comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S L := .of_algebraMap_eq' rfl
  let : Algebra (FractionRing R) L :=
    ((algebraMap (FractionRing S) L).comp (algebraMap (FractionRing R) (FractionRing S))).toAlgebra
  have : IsScalarTower (FractionRing R) (FractionRing S) L := .of_algebraMap_eq' rfl
  have : IsScalarTower R (FractionRing S) L := .to₁₃₄ R S _ _
  have : IsScalarTower R (FractionRing R) L := .to₁₂₄ R _ (FractionRing S) _
  have : FiniteDimensional (FractionRing R) L := Module.Finite.trans (FractionRing S) L
  have := finite_integralClosure (R := R) (FractionRing R) L
  -- The integral closure of `S` in `L` is that of `R`, as `S` is integral over `R`.
  have : IsIntegralClosure (integralClosure S L) R L :=
    TauCeti.IsIntegralClosure.tower_bot (A := S)
  have : Module.Finite R (integralClosure S L) :=
    .equiv (IsIntegralClosure.equiv R (integralClosure R L) L (integralClosure S L)).toLinearEquiv
  exact .of_restrictScalars_finite R S _

/-- Being Japanese is invariant under ring isomorphisms. -/
theorem _root_.RingEquiv.isJapanese {S : Type v} [CommRing S] [IsDomain S] [IsJapanese R]
    (e : R ≃+* S) : IsJapanese S :=
  let : Algebra R S := e.toRingHom.toAlgebra
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr e.injective
  have : Module.Finite R S := RingHom.Finite.of_surjective _ e.surjective
  of_finite R S

end IsJapanese

/-- **Finiteness of the integral closure in a separable extension.** Let `R` be a Noetherian
domain with fraction field `K`, let `M` be a finite extension of `K` in which the integral closure
of `R` is a finite `R`-module, and let `E` be a finite separable extension of `M`. Then the
integral closure of `R` in `E` is a finite `R`-module. For `M = K` this says that the integral
closure of a Noetherian N-1 domain in a finite separable extension of its fraction field is
finite. Stacks, Lemma 10.161.8 (032L) for normal `R`, applied to the integral closure of `R` in
`M`. -/
theorem finite_integralClosure_of_isSeparable [IsNoetherianRing R]
    (K : Type*) (M : Type*) (E : Type*) [Field K] [Algebra R K] [IsFractionRing R K] [Field M]
    [Algebra K M] [Algebra R M] [IsScalarTower R K M] [FiniteDimensional K M]
    [Module.Finite R (integralClosure R M)] [Field E] [Algebra M E] [Algebra R E]
    [IsScalarTower R M E] [FiniteDimensional M E] [Algebra.IsSeparable M E] :
    Module.Finite R (integralClosure R E) := by
  have : IsDomain R := (IsFractionRing.isDomain_iff_isField (K := K)).mpr (Field.toIsField K)
  -- The integral closure `B` of `R` in `M` is finite over `R`, hence a Noetherian integrally
  -- closed domain with fraction field `M`, and the integral closure of `R` in `E` is that of
  -- `B`, which is finite over `B` since `E / M` is separable.
  let B := integralClosure R M
  have : IsNoetherianRing B := isNoetherian_of_tower R inferInstance
  have : IsFractionRing B M := integralClosure.isFractionRing_of_finite_extension K M
  have : IsIntegrallyClosed B := integralClosure.isIntegrallyClosedOfFiniteExtension K
  have : Module.Finite B (integralClosure B E) :=
    IsIntegralClosure.finite B M E (integralClosure B E)
  have : Module.Finite R (integralClosure B E) := .trans B _
  have : IsIntegralClosure (integralClosure B E) R E :=
    TauCeti.IsIntegralClosure.tower_bot (A := B)
  exact .equiv (IsIntegralClosure.equiv R (integralClosure B E) E
    (integralClosure R E)).toLinearEquiv

/-- **Testing the Japanese property on purely inseparable extensions.** A Noetherian domain `R`
with fraction field `K` is Japanese as soon as its integral closure in every finite purely
inseparable extension of `K` is a finite `R`-module. Stacks, Lemma 10.161.12 (032N), where `K`
has characteristic `p > 0`; no hypothesis on the characteristic is needed. -/
theorem IsJapanese.of_isPurelyInseparable [IsDomain R] [IsNoetherianRing R] (K : Type v)
    [Field K] [Algebra R K] [IsFractionRing R K]
    (h : ∀ (M : Type u) [Field M] [Algebra K M] [Algebra R M] [IsScalarTower R K M]
      [FiniteDimensional K M] [IsPurelyInseparable K M], Module.Finite R (integralClosure R M)) :
    IsJapanese R := by
  refine IsJapanese.of_finite_integralClosure K fun L _ _ _ _ _ ↦ ?_
  -- Embed `L` into a finite normal extension `E` of `K` and split `E / K` at the fixed field
  -- `M = E ^ Aut(E/K)`: `M / K` is purely inseparable and `E / M` is Galois.
  let E := IntermediateField.normalClosure K L (AlgebraicClosure L)
  let _ : Algebra R E := ((algebraMap K E).comp (algebraMap R K)).toAlgebra
  have : IsScalarTower R K E := .of_algebraMap_eq' rfl
  let M := IntermediateField.fixedField (⊤ : Subgroup (E ≃ₐ[K] E))
  have : IsPurelyInseparable K M := IntermediateField.isPurelyInseparable_fixedField_top K E
  have : IsGalois M E := IsGalois.of_fixed_field E (⊤ : Subgroup (E ≃ₐ[K] E))
  -- `R` acts on `M` through `K` (`IntermediateField.algebra'`), so the tower `R → M → E` is the
  -- tower `R → K → E` and holds by definition.
  have : IsScalarTower R M E := .of_algebraMap_eq' rfl
  -- The integral closure of `R` in `M` is finite by hypothesis, and `E / M` is separable.
  have : Module.Finite R (integralClosure R M) := h M
  have : Module.Finite R (integralClosure R E) := finite_integralClosure_of_isSeparable K M E
  -- Finiteness descends from `E` to `L` because `R` is Noetherian.
  exact TauCeti.IsIntegralClosure.finite_of_injective (C' := integralClosure R E)
    (((IsScalarTower.toAlgHom K L E).restrictScalars R).comp (integralClosure R L).val)
    ((algebraMap L E).injective.comp Subtype.val_injective)

section LocalCriterion

/-! ### The N-1 local criterion

Let `R` be a Noetherian domain with fraction field `K` and let `f : R` be nonzero with `R_f`
integrally closed. Every element `x` of `K` integral over `R` then lies in `R_f`, so `f ^ n • x ∈ R`
for some `n`: the integral closure is the increasing union of the finite `R`-modules
`integralPow f n` of integral `x` with `f ^ n • x ∈ R`. Multiplication by `f` embeds each quotient
`integralPow f (n + 2) / integralPow f (n + 1)` into the previous one, so the annihilators
`integralPowColon f n` of these quotients form an ascending chain of ideals, which stabilizes. If
`R_𝔪` is N-1, finitely many generators of its integral closure, after clearing denominators
outside `𝔪`, lie in some `integralPow f n`, so `integralPowColon f n` is not contained in `𝔪`.
When this holds at every maximal ideal the stable value of the chain is `R`, the chain
`integralPow f n` is eventually constant, and the integral closure is finite.
-/

variable {K : Type v} [Field K] [Algebra R K]

end LocalCriterion

end TauCeti.Ring
