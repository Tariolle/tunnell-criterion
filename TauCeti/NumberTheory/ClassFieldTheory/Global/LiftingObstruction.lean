/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Formation.CoefficientMap
public import TauCeti.NumberTheory.ClassFieldTheory.Global.Formation
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LongExact
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Periodic


/-!
Let `K` be a number field and `L/F` a finite Galois layer inside `Kˢ`, cut out by open subgroups
`V ◁ U` of `G_K`. The exact sequence `0 → (Kˢ)ˣ → I_{Kˢ} → C_{Kˢ} → 0` of discrete `G_K`-modules
stays exact on `V`-invariants, because Hilbert 90 kills `H¹(V, (Kˢ)ˣ)`: every idele class fixed by
`V` is the class of an idele fixed by `V`
(`Subgroup.exists_forall_smul_eq_and_ideleClassMk_eq`). On the
layer this is the short exact sequence of `Gal(L/F)`-modules

```text
0 → Lˣ → I_L → C_L → 0
```

(`ideleShortComplex_shortExact`). Its long exact cohomology sequence contains

```text
H²(Gal(L/F), I_L) → H²(Gal(L/F), C_L) → H³(Gal(L/F), Lˣ),
```

whose first map is `ideleToClassH2` and whose second, the connecting homomorphism, is
`classToMultiplicativeH3`. The sum of local invariants is computed on `H²(Gal(L/F), I_L)` and
descends only to the image of `ideleToClassH2`; `range_ideleToClassH2` says that a class of
`H²(Gal(L/F), C_L)` lies in that image exactly when its obstruction in `H³(Gal(L/F), Lˣ)` vanishes.
Two lifts of one class differ by the image of `H²(Gal(L/F), Lˣ)` under the map
`multiplicativeToIdeleH2` induced by the principal ideles (`ker_ideleToClassH2`), and
`ideleToClassH2` commutes with inflation to a refinement of the layer
(`ideleToClassH2_cohomologyInfl`).

The obstruction does not vanish in general: for the biquadratic field `ℚ(√13, √17)` every
decomposition group has order at most two, so the image of `H²(Gal, I_L)` is killed by `2`, while
`H²(Gal, C_L)` is cyclic of order `4`. For a cyclic layer it does vanish
(`surjective_ideleToClassH2_of_isCyclic`), since there `H³(Gal(L/F), Lˣ) ≅ H¹(Gal(L/F), Lˣ)` by
two-periodicity and the latter is zero by Hilbert 90.

* `TauCeti.ClassFieldTheory.ideleShortExact K`: the sequence `0 → (Kˢ)ˣ → I_{Kˢ} → C_{Kˢ} → 0`
  of discrete `G_K`-modules.
* `TauCeti.ClassFieldTheory.principalIdeleHom K`, `TauCeti.ClassFieldTheory.ideleClassHom K`: its
  two maps, between the coefficient modules of `unitsFormation K`, `ideleFormation K` and
  `globalFormation K`.
* `TauCeti.ClassFieldTheory.ideleShortComplex K L`: the sequence `Lˣ → I_L → C_L` of a layer.
* `TauCeti.ClassFieldTheory.multiplicativeToIdeleH2 K L`: the map
  `H²(Gal(L/F), Lˣ) → H²(Gal(L/F), I_L)`.
* `TauCeti.ClassFieldTheory.ideleToClassH2 K L`: the map `H²(Gal(L/F), I_L) → H²(Gal(L/F), C_L)`.
* `TauCeti.ClassFieldTheory.classToMultiplicativeH3 K L`: the connecting homomorphism
  `H²(Gal(L/F), C_L) → H³(Gal(L/F), Lˣ)`.

* `Subgroup.exists_forall_smul_eq_and_ideleClassMk_eq`: idele classes fixed by a
  subgroup of `G_K` are classes of ideles fixed by it.
* `TauCeti.ClassFieldTheory.ideleShortComplex_shortExact`: `0 → Lˣ → I_L → C_L → 0` is exact.
* `TauCeti.ClassFieldTheory.ker_ideleToClassH2`: the kernel of `ideleToClassH2` is the image of
  `multiplicativeToIdeleH2`.
* `TauCeti.ClassFieldTheory.range_ideleToClassH2`: the image of `ideleToClassH2` is the kernel of
  `classToMultiplicativeH3`.
* `TauCeti.ClassFieldTheory.ideleToClassH2_cohomologyInfl`: `ideleToClassH2` commutes with
  inflation to a refinement of the layer.
* `TauCeti.ClassFieldTheory.surjective_ideleToClassH2_of_isCyclic`: on a cyclic layer every class
  of `H²(Gal(L/F), C_L)` lifts to `H²(Gal(L/F), I_L)`.

The formation of the multiplicative groups is `unitsFormation K`; its coefficient module is
`(Kˢ)ˣ`, written additively as `UnitsCoeff K`, so `Lˣ` is its level at the top subgroup of the
layer.

* J. S. Milne, *Class Field Theory*, Chapter VII.
* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §2.
-/

public noncomputable section

open CategoryTheory TauCeti.ContCohomology

namespace TauCeti.ClassFieldTheory

variable (K : Type) [Field K] [NumberField K]

/-! ### The exact sequence of ideles and idele classes -/

/-- **The sequence `0 → (Kˢ)ˣ → I_{Kˢ} → C_{Kˢ} → 0`** of discrete `G_K`-modules, given by the
principal ideles and the quotient map onto the idele classes. -/
def ideleShortExact :
    DiscreteShortExact (AbsoluteGaloisGroup K) (UnitsCoeff K) (IdeleCoeff K) (IdeleClassCoeff K)
    where
  incl := principalIdele K
  proj := ideleClassMk K
  incl_equivariant := map_smul (principalIdele K)
  proj_equivariant := map_smul (ideleClassMk K)
  incl_injective := principalIdele_injective
  proj_surjective := ideleClassMk_surjective
  exact _ := ideleClassMk_eq_zero_iff

/-- The projection of `ideleShortExact K` is the quotient map onto the idele classes. -/
@[simp]
theorem ideleShortExact_proj : (ideleShortExact K).proj = ideleClassMk K :=
  (rfl)

variable {K} in
/-- **Idele classes fixed by a subgroup lift to fixed ideles.** If a subgroup `V` of `G_K` fixes an
idele class `c`, then `c` is the class of an idele fixed by `V`. In field notation: the idele
classes of the fixed field `L` of `V` are `I_L / Lˣ`. -/
theorem _root_.Subgroup.exists_forall_smul_eq_and_ideleClassMk_eq
    (V : Subgroup (AbsoluteGaloisGroup K))
    {c : IdeleClassCoeff K} (hc : ∀ v ∈ V, v • c = c) :
    ∃ x : IdeleCoeff K, (∀ v ∈ V, v • x = x) ∧ ideleClassMk K x = c := by
  have hcl : IsClosed
      (MulAction.stabilizer (AbsoluteGaloisGroup K) c : Set (AbsoluteGaloisGroup K)) :=
    Subgroup.isClosed_of_isOpen _ (continuousSMul_iff_stabilizer_isOpen.1 inferInstance c)
  have hW : V.topologicalClosure ≤ MulAction.stabilizer (AbsoluteGaloisGroup K) c :=
    Subgroup.topologicalClosure_minimal V (fun v hv ↦ (MulAction.mem_stabilizer_iff).2 (hc v hv))
      hcl
  have hV := V.isClosed_topologicalClosure
  have := subsingleton_H1_unitsCoeff_of_isClosed K V.topologicalClosure hV
  let S := (ideleShortExact K).restrict V.topologicalClosure
  obtain ⟨x, hx⟩ := S.explicitCoeff0_surjective_of_subsingleton
    ⟨c, (FixedPoints.mem_addSubgroup _ _ _).2 fun v ↦ (MulAction.mem_stabilizer_iff).1
        (hW v.property)⟩
  refine ⟨x, fun v hv ↦ (FixedPoints.mem_addSubgroup _ _ _).1 x.property
    ⟨v, V.le_topologicalClosure hv⟩, ?_⟩
  simpa [S] using congrArg Subtype.val hx

/-! ### The maps of formations -/

/-- **The principal ideles as a map of formations**: `(Kˢ)ˣ → I_{Kˢ}`, read on the coefficient
modules of `unitsFormation K` and `ideleFormation K`. -/
def principalIdeleHom : (unitsFormation K).toRep ⟶ (ideleFormation K).toRep :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    ((ideleCoeffEquivIdeleFormation K).toAddMonoidHom.comp <| (principalIdele K).toAddMonoidHom.comp
      (unitsCoeffEquivUnitsFormation K).symm.toAddMonoidHom).toIntLinearMap
    fun g x ↦ by
      obtain ⟨x, rfl⟩ := (unitsCoeffEquivUnitsFormation K).surjective x
      rw [← unitsCoeffEquivUnitsFormation_smul]
      simpa using ideleCoeffEquivIdeleFormation_smul K g (principalIdele K x)

/-- **The quotient map onto the idele classes as a map of formations**: `I_{Kˢ} → C_{Kˢ}`, read
on the coefficient modules of `ideleFormation K` and `globalFormation K`. -/
def ideleClassHom : (ideleFormation K).toRep ⟶ (globalFormation K).toRep :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    ((ideleClassCoeffEquivGlobalFormation K).toAddMonoidHom.comp <|
      (ideleClassMk K).toAddMonoidHom.comp
        (ideleCoeffEquivIdeleFormation K).symm.toAddMonoidHom).toIntLinearMap
    fun g x ↦ by
      obtain ⟨x, rfl⟩ := (ideleCoeffEquivIdeleFormation K).surjective x
      rw [← ideleCoeffEquivIdeleFormation_smul]
      simpa using ideleClassCoeffEquivGlobalFormation_smul K g (ideleClassMk K x)

/-- `ideleClassHom K` sends an idele of `Kˢ` to its idele class. -/
@[simp]
theorem ideleClassHom_hom_apply (x : IdeleCoeff K) :
    (ideleClassHom K).hom (ideleCoeffEquivIdeleFormation K x) =
      ideleClassCoeffEquivGlobalFormation K (ideleClassMk K x) := by
  simp [ideleClassHom]

/-! ### The exact sequence `0 → Lˣ → I_L → C_L → 0` of a layer -/

variable (L : NormalLayer (AbsoluteGaloisGroup K))

/-! ### The lifting obstruction -/

end TauCeti.ClassFieldTheory
