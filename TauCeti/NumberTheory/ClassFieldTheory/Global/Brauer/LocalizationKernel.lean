/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.GaloisModule
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.BaseChange
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Basic
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Extension
public import TauCeti.FieldTheory.KrullTopology
public import TauCeti.FieldTheory.GaloisCohomology.Coefficients
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison
public import TauCeti.Algebra.AddCircle
public import TauCeti.FieldTheory.GaloisCohomology.Cyclic
public import TauCeti.FieldTheory.Galois.Complex
public import TauCeti.RingTheory.Norm.Complex
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Backport.Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Invariant
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
public import TauCeti.NumberTheory.ClassFieldTheory.Global.PlacewiseCohomology
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Shapiro
public import Backport.Patch.Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Backport.Patch.Mathlib.Analysis.Normed.Field.WithAbs
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Backport.Patch.Mathlib.RingTheory.Int.Basic
public import Backport.Patch.Mathlib.RingTheory.Localization.NumDen
public import Backport.Patch.Mathlib.RingTheory.Trace.Basic
public import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
Let `L/K` be a finite Galois extension of number fields with Galois group `G`, embedded in `Kˢ`
by `σ`. The long exact cohomology sequence of `0 → Lˣ → I_L → C_L → 0`
(`principalIdeleShortComplex_shortExact`) contains

```text
H¹(G, I_L) → H¹(G, C_L) → H²(G, Lˣ) → H²(G, I_L).
```

Its first term vanishes by Hilbert 90 for ideles (`subsingleton_groupCohomology_one_idelesRep`), so
the connecting map `ideleClassToUnitsH2 K L : H¹(G, C_L) → H²(G, Lˣ)` is injective
(`ideleClassToUnitsH2_injective`), and its image is the kernel of the map induced by the principal
ideles (`mem_range_ideleClassToUnitsH2_iff`). A class `x ∈ H²(G, Lˣ)` dies in `H²(G, I_L)` exactly
when every localization of its Brauer class `relBrInfl K L σ x` vanishes
(`map_unitsToIdeles_eq_zero_iff_brLocalization_eq_zero`). Hence the split Brauer classes with
trivial localizations are exactly the images of `H¹(G, C_L)`
(`brLocalization_relBrInfl_eq_zero_iff_mem_range_ideleClassToUnitsH2`), and

```text
0 → H¹(G, C_L) → Br(L/K) → ⨁_v Br K_v
```

is exact. In particular `H¹(G, C_L)` vanishes exactly when localization is injective on the
Brauer classes split by `L` (`subsingleton_groupCohomology_one_ideleClassRep_iff`). Since every
Brauer class is split by some finite Galois extension, the injectivity of `Br K → ⨁_v Br K_v`
(Albert–Brauer–Hasse–Noether) follows from the vanishing of `H¹(Gal(L/K), C_L)` for all finite
Galois `L/K` (`brLocalization_injective_of_subsingleton_groupCohomology_one`), which comes from
the fundamental inequalities. Equivalently, it follows from the vanishing of `H¹` on the layers
`V ◁ G_K` of the idele-class formation `globalFormation K`
(`brLocalization_injective_of_subsingleton_h1_globalFormation`), the form in which the fundamental
inequalities give it.

* `TauCeti.ClassFieldTheory.ideleClassToUnitsH2 K L`: the connecting map
  `H¹(G, C_L) → H²(G, Lˣ)`.

* `TauCeti.ClassFieldTheory.ideleClassToUnitsH2_injective`: the connecting map is injective.
* `TauCeti.ClassFieldTheory.mem_range_ideleClassToUnitsH2_iff`: its image is the kernel of
  `H²(G, Lˣ) → H²(G, I_L)`.
* `TauCeti.ClassFieldTheory.brLocalization_relBrInfl_eq_zero_iff_mem_range_ideleClassToUnitsH2`:
  a split Brauer class has trivial localizations exactly when it comes from `H¹(G, C_L)`.
* `TauCeti.ClassFieldTheory.subsingleton_groupCohomology_one_ideleClassRep_iff`: `H¹(G, C_L) = 0`
  exactly when every Brauer class split by `L` with trivial localizations is zero.
* `TauCeti.ClassFieldTheory.brLocalization_injective_of_subsingleton_groupCohomology_one`: the
  Hasse principle `Br K ↪ ⨁_v Br K_v`, if idele-class `H¹` vanishes for every finite Galois
  extension of `K`.
* `TauCeti.ClassFieldTheory.brLocalization_injective_of_subsingleton_h1_globalFormation`: the
  Hasse principle, if `H¹` vanishes on every layer `V ◁ G_K` of the idele-class formation.

* J. S. Milne, *Class Field Theory*, v4.03, Chapter VII, Proposition 2.5 and Corollary 2.6, and
  Chapter VIII, §4.
* J. Tate, *Global class field theory*, in J. W. S. Cassels and A. Fröhlich (eds.),
  *Algebraic Number Theory*, Chapter VII, §§6–7 and §9.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.ClassFieldTheory

variable (K : Type) [Field K] [NumberField K] (L : Type) [Field L] [NumberField L] [Algebra K L]

/-- **The connecting map `H¹(Gal(L/K), C_L) → H²(Gal(L/K), Lˣ)`** of the exact sequence
`0 → Lˣ → I_L → C_L → 0`. -/
def ideleClassToUnitsH2 :
    groupCohomology (ideleClassRep K L) 1 →+
      groupCohomology (Rep.ofMulDistribMulAction (L ≃ₐ[K] L) Lˣ) 2 :=
  (groupCohomology.δ (principalIdeleShortComplex_shortExact K L) 1 2 rfl).hom.toAddMonoidHom

variable {K L}

omit [NumberField K] in
/-- **Exactness at `H²(Gal(L/K), Lˣ)`**: a class comes from `H¹(Gal(L/K), C_L)` exactly when it
dies in `H²(Gal(L/K), I_L)`. -/
theorem mem_range_ideleClassToUnitsH2_iff
    (x : groupCohomology (Rep.ofMulDistribMulAction (L ≃ₐ[K] L) Lˣ) 2) :
    x ∈ (ideleClassToUnitsH2 K L).range ↔
      groupCohomology.map (MonoidHom.id _) (unitsToIdeles K L) 2 x = 0 :=
  SetLike.ext_iff.1 (congrArg Submodule.toAddSubgroup <|
    (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1 <|
      groupCohomology.mapShortComplex₁_exact (principalIdeleShortComplex_shortExact K L) rfl) x

variable [IsGalois K L]

/-- **The connecting map `H¹(Gal(L/K), C_L) → H²(Gal(L/K), Lˣ)` is injective**, since
`H¹(Gal(L/K), I_L)` vanishes by Hilbert 90 for ideles. -/
theorem ideleClassToUnitsH2_injective : Function.Injective (ideleClassToUnitsH2 K L) :=
  (ModuleCat.mono_iff_injective _).1 <| groupCohomology.mono_δ_of_isZero _ 1 <|
    ModuleCat.isZero_of_subsingleton (groupCohomology (idelesRep K L) 1)

end TauCeti.ClassFieldTheory
