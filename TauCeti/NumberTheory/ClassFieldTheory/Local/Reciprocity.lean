/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.PowerClassGroup.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.ArtinMap
public import TauCeti.NumberTheory.ClassFieldTheory.Local.ClassFormation
public import TauCeti.NumberTheory.ClassFieldTheory.UnitsLayer


/-!
Let `K` be a nonarchimedean local field and `L/K` a finite Galois extension, embedded in the
separable closure `Kˢ` by `ι : L →ₐ[K] Kˢ`. The local class formation
`TauCeti.ClassFieldTheory.localClassFormation K` has an abstract Artin reciprocity isomorphism
`ClassFormation.artinEquiv` on the layer `V ◁ G_K` of `L`, from the norm quotient of the layer to
the abelianized Galois group of the layer. Reading its two ends through the identifications of
`TauCeti.ClassFieldTheory.UnitsLayer`,

* the norm quotient of the layer with `Kˣ / N_{L/K}(Lˣ)` (`layerNormQuotientEquiv`), and
* the Galois group of the layer with `Gal(L/K)`, by restriction along `ι` (`layerGalEquiv ι`),

gives **finite local reciprocity** `localArtinEquiv K L ι : Kˣ / N_{L/K}(Lˣ) ≃ Gal(L/K)^ab`,
written additively, and the **local Artin map** `localArtinMap K L ι : Kˣ → Gal(L/K)^ab`.
They are the abstract Artin equivalence and Artin map of the local class formation transported
along these identifications, and nothing else (`localArtinEquiv_mk`); in particular the kernel of
the local Artin map is the norm group `N_{L/K}(Lˣ)` (`ker_localArtinMap`) and it is surjective.

The layer of `L` does not depend on `ι`, and changing `ι` changes `layerGalEquiv ι` only by an
inner automorphism of `Gal(L/K)`, which is trivial on the abelianization. So finite local
reciprocity does not depend on the embedding (`localArtinEquiv_eq_of_iota`), and its
multiplicative form `normResidue K L : Kˣ / N_{L/K}(Lˣ) ≃* Gal(L/K)^ab` is canonical
(`toAdditive_normResidue`).

* `TauCeti.ClassFieldTheory.localArtinEquiv K L ι`: finite local reciprocity
  `Kˣ / N_{L/K}(Lˣ) ≃ Gal(L/K)^ab`, written additively.
* `TauCeti.ClassFieldTheory.localArtinMap K L ι`: the local Artin map `Kˣ → Gal(L/K)^ab`.
* `TauCeti.ClassFieldTheory.normResidue K L`: the norm residue isomorphism, the multiplicative
  form of finite local reciprocity.

* `TauCeti.ClassFieldTheory.localArtinEquiv_mk`: finite local reciprocity is the Artin map of the
  local class formation, read through the identifications of the layer of `L`.
* `TauCeti.ClassFieldTheory.localArtinEquiv_eq_of_iota`: finite local reciprocity does not
  depend on the embedding of `L` into `Kˢ`.
* `TauCeti.ClassFieldTheory.ker_localArtinMap`,
  `TauCeti.ClassFieldTheory.localArtinMap_eq_zero_iff`: the kernel of the local Artin map is the
  norm group `N_{L/K}(Lˣ)`.
* `TauCeti.ClassFieldTheory.surjective_localArtinMap`: the local Artin map is surjective.
* `TauCeti.ClassFieldTheory.toAdditive_normResidue`: `normResidue` is finite local reciprocity
  for every embedding.
* `TauCeti.ClassFieldTheory.index_normGroup_of_isMulCommutative`: the norm group of a finite
  abelian extension has index equal to the degree.
* `TauCeti.ClassFieldTheory.comap_normUnits_normGroup`: for a tower `E/F/K` with `E/K` abelian,
  `N_{F/K}⁻¹(N_{E/K}(Eˣ)) = N_{E/F}(Eˣ)`.

* E. Artin and J. Tate, *Class Field Theory*, Chapter XIV, §§4–5.
* J.-P. Serre, *Local Fields*, Chapter XI, §3.
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  (L : Type*) [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-! ### Finite local reciprocity -/

/-- **Finite local reciprocity** `Kˣ / N_{L/K}(Lˣ) ≃ Gal(L/K)^ab` for a finite Galois extension
`L/K` of a nonarchimedean local field, embedded in the separable closure by `ι`: the abstract
Artin reciprocity isomorphism `ClassFormation.artinEquiv` of the local class formation on the
layer of `L`, read through `layerNormQuotientEquiv K L` and `layerGalEquiv ι`. It does not depend
on `ι` (`localArtinEquiv_eq_of_iota`). -/
def localArtinEquiv (ι : L →ₐ[K] SeparableClosure K) :
    Additive (Kˣ ⧸ normGroup K L) ≃+ Additive (Abelianization Gal(L/K)) :=
  (layerNormQuotientEquiv K L).trans <|
    ((localClassFormation K).artinEquiv
        (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L))).trans
      (MulEquiv.toAdditive (layerGalEquiv ι).abelianizationCongr)

/-! ### The local Artin map -/

/-! ### The norm residue isomorphism -/

/-- The **norm residue isomorphism** `Kˣ / N_{L/K}(Lˣ) ≃* Gal(L/K)^ab`: the multiplicative form of
finite local reciprocity `localArtinEquiv`, for the embedding of `L` into the separable closure
supplied by `IsSepClosed.lift`. Since finite local reciprocity does not depend on the embedding,
it is the multiplicative form of `localArtinEquiv K L ι` for every `ι` (`toAdditive_normResidue`).
-/
def normResidue : (Kˣ ⧸ normGroup K L) ≃* Abelianization Gal(L/K) :=
  MulEquiv.toAdditive.symm (localArtinEquiv K L (IsSepClosed.lift : L →ₐ[K] SeparableClosure K))

/-- **`n`-th powers are norms when `n` kills the Galois group.** If `σ ^ n = 1` for every
`σ ∈ Gal(L/K)`, then `(Kˣ)ⁿ ≤ N_{L/K}(Lˣ)`: the norm residue isomorphism identifies
`Kˣ / N_{L/K}(Lˣ)` with `Gal(L/K)^ab`, a quotient of `Gal(L/K)`, so `n` kills it. -/
theorem powerSubgroup_le_normGroup_of_exponent_dvd {n : ℕ}
    (hn : Monoid.exponent Gal(L/K) ∣ n) : powerSubgroup Kˣ n ≤ normGroup K L := by
  intro x hx
  obtain ⟨y, rfl⟩ := (mem_powerSubgroup_iff n).1 hx
  have hsurj : Function.Surjective
      ((normResidue K L).symm.toMonoidHom.comp (Abelianization.of (G := Gal(L/K)))) :=
    (normResidue K L).symm.surjective.comp (QuotientGroup.mk'_surjective _)
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
  exact Monoid.exponent_dvd_iff_forall_pow_eq_one.mp ((MonoidHom.exponent_dvd hsurj).trans hn) _

/-! ### Norm groups in a tower -/

section Tower

variable {K} (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Algebra K F] (E : Type*) [Field E] [Algebra K E] [Algebra F E]
  [IsScalarTower K F E] [FiniteDimensional K E] [FiniteDimensional F E] [IsAbelianGalois K E]

end Tower

end TauCeti.ClassFieldTheory
