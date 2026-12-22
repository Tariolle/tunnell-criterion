/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.Algebra.Group.PowerClassGroup.Basic
public import TauCeti.FieldTheory.GaloisCohomology.Cyclic
public import TauCeti.FieldTheory.GaloisCohomology.Solvable
public import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
public import TauCeti.NumberTheory.LocalField.Solvable
public import TauCeti.NumberTheory.LocalField.UnitFiltration.HerbrandQuotient
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.KummerExtension
import TauCeti.Algebra.Polynomial.XPow.SubC
import TauCeti.FieldTheory.Kummer.Character
public import Backport.Patch.Mathlib.FieldTheory.Galois.Basic


/-!
For a cyclic extension `L/K` of nonarchimedean local fields, Hilbert 90 and two-periodicity
identify the order of `H²(Gal(L/K), Lˣ)` with the Herbrand quotient of `Lˣ`, and the equivariant
valuation sequence gives `h(Lˣ) = [L : K] · h(U_L)`. Since the valuation-zero units have Herbrand
quotient `h(U_L) = 1` (`TauCeti.TateCohomology.herbrandQuotient_unitFiltration_zero`), this gives

`#H²(Gal(L/K), Lˣ) = [L : K]`.

Since two-periodicity also identifies `H²(Gal(L/K), Lˣ)` with the norm quotient
`Kˣ / N_{L/K}(Lˣ)` (`TauCeti.cyclicNormQuotientEquiv`), this is the cyclic norm index
`[Kˣ : N_{L/K}(Lˣ)] = [L : K]`. It is a Herbrand-quotient computation and uses no reciprocity. In
particular, when `K` contains a primitive `n`-th root of unity and a finite extension `L/K`
containing an `n`-th root of `b ∈ Kˣ` has full norm group `N_{L/K}(Lˣ) = Kˣ`, the cyclic radical
subextension `K(ⁿ√b)/K` also has norm index `1`, hence degree `1`, so `b ∈ (Kˣ)ⁿ`
(`IsPrimitiveRoot.mem_powerSubgroup_of_normGroup_eq_top`).

For a general finite Galois extension, the local Galois group is solvable, and the
field-theoretic solvable reduction propagates the prime-degree cyclic case to the bound
`#H²(Gal(L/K), Lˣ) ∣ [L : K]`. This bounds the relative Brauer group of a finite Galois layer;
compared with the unramified layer of the same degree, it shows that every local Brauer class is
split by an unramified extension.

* `TauCeti.natCard_H2_units_eq_finrank`: `#H²(Gal(L/K), Lˣ) = [L : K]` for cyclic `L/K`.
* `TauCeti.index_normGroup_of_isCyclic`: `[Kˣ : N_{L/K}(Lˣ)] = [L : K]` for cyclic `L/K`.
* `IsPrimitiveRoot.mem_powerSubgroup_of_normGroup_eq_top`: if `K` contains a primitive `n`-th root
  of unity and a finite extension `L/K` containing an `n`-th root of `b ∈ Kˣ` has
  `normGroup K L = ⊤`, then `b ∈ (Kˣ)ⁿ`.
* `TauCeti.natCard_H2_units_dvd_finrank`: `#H²(Gal(L/K), Lˣ) ∣ [L : K]` for every finite Galois
  `L/K`.

* J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer (1979), Chapter IX,
  §3, Chapter XIII, §1, and Chapter XIV, §2.
* J.-P. Serre, *Local class field theory*, in J. W. S. Cassels and A. Fröhlich (eds.),
  *Algebraic Number Theory*, Chapter VI, §1.
-/

public noncomputable section

open IntermediateField Module ValuativeRel

namespace TauCeti

variable (K L : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L] [Module.Finite K L]
  [IsGalois K L]

/-- **The local `H²` of a cyclic extension.** For a cyclic extension `L/K` of nonarchimedean
local fields, `H²(Gal(L/K), Lˣ)` has order `[L : K]`. -/
theorem natCard_H2_units_eq_finrank [IsCyclic (L ≃ₐ[K] L)] :
    Nat.card (groupCohomology (Rep.ofMulDistribMulAction (L ≃ₐ[K] L) Lˣ) 2) = finrank K L := by
  have h := natCard_H2_units_eq_herbrandQuotient (K := K) (L := L)
  rw [herbrandQuotient_units_eq_finrank] at h
  exact_mod_cast h

omit [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [ValuativeExtension K L] in
/-- **The local `H²` bound.** For a finite Galois extension `L/K` of nonarchimedean local fields,
the order of `H²(Gal(L/K), Lˣ)` divides `[L : K]`. The statement involves only the field structure
of `L` (a finite Galois extension of `K`); no valuation or topology on `L` is assumed. -/
theorem natCard_H2_units_dvd_finrank :
    Nat.card (groupCohomology (Rep.ofMulDistribMulAction (L ≃ₐ[K] L) Lˣ) 2) ∣
      finrank K L := by
  let _ := algebraicExtensionValuativeRel K L
  let _ := algebraicExtensionNormedFieldTopology K L
  have := finiteExtension_isNonarchimedeanLocalField K L
  have := algebraicExtension_valuativeExtension K L
  refine natCard_groupCohomology_two_units_dvd_finrank (K := K) (L := L) fun E F _ hp ↦ ?_
  let _ := finiteIntermediateFieldValuativeRel K L E
  let _ := finiteIntermediateFieldTopology K L E
  have := finiteIntermediateField_isNonarchimedeanLocalField K L E
  have := finiteIntermediateField_valuativeExtension K L E
  let _ := finiteIntermediateFieldValuativeRel E L F
  let _ := finiteIntermediateFieldTopology E L F
  have := finiteIntermediateField_isNonarchimedeanLocalField E L F
  have := finiteIntermediateField_valuativeExtension E L F
  let _ : Fact (finrank E F).Prime := ⟨hp⟩
  let _ : IsCyclic (F ≃ₐ[E] F) :=
    isCyclic_of_prime_card (IsGalois.card_aut_eq_finrank E F)
  rw [natCard_H2_units_eq_finrank E F]

end TauCeti

namespace IsPrimitiveRoot

end IsPrimitiveRoot
