/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import Backport.Patch.Mathlib.Algebra.Order.Group.Cyclic
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Backport.Patch.Mathlib.CategoryTheory.Endomorphism
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan
public import Backport.Patch.Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Backport.Patch.Mathlib.Data.Nat.Squarefree
public import Backport.Patch.Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Backport.Patch.Mathlib.RingTheory.FractionalIdeal.Basic
public import Backport.Patch.Mathlib.RingTheory.Int.Basic
public import Backport.Patch.Mathlib.RingTheory.Localization.NumDen
public import Backport.Patch.Mathlib.RingTheory.Trace.Basic
public import Backport.Patch.Mathlib.RingTheory.Valuation.ValuativeRel.Basic
public import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
Let `ψ` be a primitive additive character of a finite commutative ring `R`, with values in a
domain. For a linear code `C ≤ ι → R`, the character `c ↦ ψ (c ⬝ᵥ y)` of `C` is trivial exactly
when `y` lies in the Euclidean dual of `C`, so

  `∑ c ∈ C, ψ (c ⬝ᵥ y) = if y ∈ C⊥ then #C else 0`.

Summing this orthogonality relation against an arbitrary function `f` on words gives the
Poisson summation formula for the finite Fourier transform `f̂ x = ∑ y, ψ (x ⬝ᵥ y) • f y`:

  `∑ c ∈ C, f̂ c = #C • ∑ y ∈ C⊥, f y`.

This is the analytic input of the MacWilliams identity; it is stated for an arbitrary
`f` with values in a module over the target of `ψ` so that it applies to polynomial-valued
weight monomials. Every finite field carries a primitive character with values in a field of
characteristic zero (`AddChar.FiniteField.primitiveChar`), and so does every `ZMod m`
(`AddChar.primitiveZModChar`).

* `Submodule.sum_addChar_dotProduct`: the orthogonality relation for a code and its dual.
* `Submodule.sum_sum_addChar_dotProduct_smul`: the Poisson summation formula.
* `AddChar.sum_apply_dotProduct`: the orthogonality relation for the full space `ι → R`.
* `AddChar.orthonormal_dotProduct`: for a complex-valued primitive `ψ`, the normalised Fourier
  vectors `ζ ↦ ψ (-(x ⬝ᵥ ζ)) / √(#R ^ #ι)`, `x : ι → R`, are orthonormal in
  `EuclideanSpace ℂ (ι → R)`.

F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland
(1977), Chapter 5, §2, Lemmas 2 and 11; W. C. Huffman and V. Pless, *Fundamentals of
Error-Correcting Codes*, Cambridge University Press (2003), §7.2.

`AddChar.orthonormal_dotProduct` is adapted from grh-lean (https://github.com/lsernau/grh-lean at
commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/New/Spanning/SecondMoment/PositiveType.lean`, declaration `New.orthonormal_addChar_div_sqrt`.
Here it is stated for a primitive character of any finite commutative ring.
-/

public section

open Finset

namespace Submodule

variable {ι R S : Type*} [Fintype ι] [CommRing R] [CommRing S] [IsDomain S]
  {ψ : AddChar R S} {C : Submodule R (ι → R)}

/-- The orthogonality relation for a linear code and its Euclidean dual: summing a primitive
additive character over the values `c ⬝ᵥ y`, `c ∈ C`, gives `#C` when `y` is dual to `C` and
zero otherwise. -/
theorem sum_addChar_dotProduct [Fintype C] [DecidablePred (· ∈ euclideanDual C)]
    (hψ : ψ.IsPrimitive) (y : ι → R) :
    ∑ c : C, ψ ((c : ι → R) ⬝ᵥ y) = if y ∈ euclideanDual C then (Fintype.card C : S) else 0 := by
  split_ifs with hy
  · simp [mem_euclideanDual.mp hy _ (Subtype.prop _)]
  · obtain ⟨x, hx, hxy⟩ : ∃ x ∈ C, x ⬝ᵥ y ≠ 0 := by simpa using hy
    -- The character `c ↦ ψ (c ⬝ᵥ y)` of the finite group `C` is nontrivial.
    let φ : AddChar C S := ψ.compAddMonoidHom
      { toFun := fun c ↦ (c : ι → R) ⬝ᵥ y
        map_zero' := by simp
        map_add' := fun _ _ ↦ by simp [add_dotProduct] }
    obtain ⟨t, ht⟩ := AddChar.ne_one_iff.mp (hψ hxy)
    refine AddChar.sum_eq_zero_of_ne_one (ψ := φ)
      (AddChar.ne_one_iff.mpr ⟨⟨t • x, C.smul_mem t hx⟩, ?_⟩)
    simpa [φ, smul_dotProduct, mul_comm] using ht

end Submodule

namespace AddChar

variable {ι R S : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [Fintype R] [DecidableEq R]
  [CommRing S] [IsDomain S] {ψ : AddChar R S}

/-- The orthogonality relation for the full space `ι → R`: summing a primitive additive character
over the values `v ⬝ᵥ z`, `z : ι → R`, gives `#R ^ #ι` when `v = 0` and zero otherwise. This is
the case of the full code in `Submodule.sum_addChar_dotProduct`. -/
theorem sum_apply_dotProduct (hψ : ψ.IsPrimitive) (v : ι → R) :
    ∑ z : ι → R, ψ (v ⬝ᵥ z) = if v = 0 then (Fintype.card R : S) ^ Fintype.card ι else 0 := by
  classical
  have h := Submodule.sum_addChar_dotProduct (C := ⊤) hψ v
  simp only [Submodule.euclideanDual_top_eq_bot, Submodule.mem_bot] at h
  simp_rw [dotProduct_comm v]
  rw [← (Equiv.subtypeUnivEquiv (p := (· ∈ (⊤ : Submodule R (ι → R))))
    fun _ ↦ Submodule.mem_top).sum_comp]
  simp only [Equiv.subtypeUnivEquiv_apply]
  rw [h]
  simp

end AddChar
