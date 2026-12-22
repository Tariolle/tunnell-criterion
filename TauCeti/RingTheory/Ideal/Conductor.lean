/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.RingTheory.Ideal.Maps
public import Backport.Patch.Mathlib.RingTheory.Ideal.Quotient.Operations


/-!
Let `S` be a subring of a commutative ring `R`, and let `C` be an ideal of `R` contained
in `S`. Extension and contraction are inverse for ideals coprime to `C`, and the inclusion
induces isomorphisms of their quotient rings. In particular, extension preserves primality
on this restricted family. Taking `C` to be the conductor compares ideals and residue rings
of an order with those of its normalization. That an ideal is coprime to `C` exactly when its
contraction is coprime to the contraction of `C` holds more generally in any ring.

The argument generalizes the monogenic conductor calculation in Mathlib's
`comap_map_eq_map_adjoin_of_coprime_conductor` and `quotAdjoinEquivQuotMap` to arbitrary
subrings. No integrality or finiteness assumption is needed.

* J. Neukirch, *Algebraic Number Theory*, Chapter I, §12.
* G. S. Kopp and J. C. Lagarias, *Class Field Theory for Orders of Number Fields*, §2.
-/

public section

namespace TauCeti

section Ring

variable {R : Type*} [Ring R] {S : Subring R} {C : Ideal R}

/-- An ideal is coprime to an ideal contained in the subring if and only if their
contractions are coprime. -/
theorem comap_sup_comap_eq_top_iff (hC : (C : Set R) ⊆ S) {J : Ideal R} :
    J.comap S.subtype ⊔ C.comap S.subtype = ⊤ ↔ J ⊔ C = ⊤ := by
  refine ⟨fun h ↦ top_unique <| (Ideal.map_sup_eq_top_of_coprime_comap h).ge.trans <|
    sup_le_sup_right Ideal.map_comap_le C, fun hJ ↦ ?_⟩
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp hJ)
  refine (Ideal.eq_top_iff_one _).mpr <|
    Submodule.mem_sup.mpr ⟨1 - ⟨b, hC hb⟩, ?_, ⟨b, hC hb⟩, hb, sub_add_cancel _ _⟩
  simpa [← eq_sub_of_add_eq hab] using ha

end Ring

section CommRing

variable {R : Type*} [CommRing R] {S : Subring R} {C : Ideal R}

/-- Multiplying an element of an extended ideal by an element of an ideal contained in the
subring lands in the image of the original ideal. -/
theorem mul_mem_image_of_mem_map_of_le
    (hC : (C : Set R) ⊆ S) {I : Ideal S} {c : R} (hc : c ∈ C)
    {x : R} (hx : x ∈ I.map S.subtype) : c * x ∈ S.subtype '' (I : Set S) := by
  -- Induct on the span defining ideal extension, keeping all scalar multiples in the generators.
  rw [Ideal.map, Ideal.span] at hx
  induction hx using Submodule.span_induction generalizing c with
  | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      exact ⟨⟨c, hC hc⟩ * a, I.mul_mem_left _ ha, rfl⟩
  | zero => exact ⟨0, I.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
      obtain ⟨a, ha, heqa⟩ := hx hc
      obtain ⟨b, hb, heqb⟩ := hy hc
      exact ⟨a + b, I.add_mem ha hb,
        by simpa only [map_add, mul_add] using congrArg₂ (· + ·) heqa heqb⟩
  | smul r x _ ih =>
      -- Apply the induction hypothesis with `r*c`, which is still in the ideal `C`.
      simpa only [smul_eq_mul, mul_left_comm, mul_assoc] using ih (C.mul_mem_left r hc)

/-- Contracting an extended ideal recovers it when it is coprime to the contraction of an
ambient ideal contained in the subring. -/
theorem comap_map_of_coprime_comap (hC : (C : Set R) ⊆ S)
    {I : Ideal S} (hI : I ⊔ C.comap S.subtype = ⊤) :
    (I.map S.subtype).comap S.subtype = I := by
  refine le_antisymm (fun x hx ↦ ?_) Ideal.le_comap_map
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp hI)
  obtain ⟨y, hy, hyx⟩ := mul_mem_image_of_mem_map_of_le hC hb hx
  rw [← one_mul x, ← hab, add_mul, (Subtype.ext hyx.symm : b * x = y)]
  exact I.add_mem (I.mul_mem_right x ha) hy

/-- Extending a contracted ideal recovers it when it is coprime to an ideal contained
in the subring. -/
theorem map_comap_of_coprime (hC : (C : Set R) ⊆ S)
    {J : Ideal R} (hJ : J ⊔ C = ⊤) :
    (J.comap S.subtype).map S.subtype = J := by
  refine le_antisymm Ideal.map_comap_le fun x hx ↦ ?_
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp hJ)
  have haS : a ∈ S := eq_sub_of_add_eq hab ▸ S.sub_mem S.one_mem (hC hb)
  rw [← one_mul x, ← hab, add_mul]
  exact Ideal.add_mem _
    (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem S.subtype (x := ⟨a, haS⟩) ha))
    (Ideal.mem_map_of_mem S.subtype (x := ⟨b * x, hC (C.mul_mem_right x hb)⟩)
      (J.mul_mem_left b hx))

end CommRing

end TauCeti
