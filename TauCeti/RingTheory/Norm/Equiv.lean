/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Norm.Units
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Normal.Defs
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Norm.Basic
public import Backport.Patch.Mathlib.FieldTheory.IntermediateField.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic


/-!
An isomorphism of extensions preserves the norm subgroup of the ground field's units.
This permits norm-index calculations in a model extension to be used for any isomorphic
extension. The proof uses Mathlib's `Algebra.norm_eq_of_algEquiv`. More generally, ring
isomorphisms of the ground fields and of the extensions that intertwine the algebra maps identify
the two norm groups (`RingEquiv.normGroup_eq_comap_of_equiv_equiv`), by
`Algebra.norm_eq_of_equiv_equiv`.
The identity extension has the full norm group, as do every extension of degree one and every
finite extension of an algebraically closed field, since their algebra maps are isomorphisms.

For a tower `L/F/K` with `F/K` normal, the norm `N_{L/F}` is equivariant for `Aut(L/K)`: the
norm of `σ x` is the restriction of `σ` to `F` applied to the norm of `x`, on elements and on
units. The proof uses Mathlib's `Algebra.norm_eq_of_equiv_equiv`.
-/

public section

namespace TauCeti

/-- The identity extension has the whole unit group as its norm group. -/
@[simp]
theorem normGroup_self (K : Type*) [Field K] : normGroup K K = ⊤ := by
  ext a
  simp only [mem_normGroup_iff, Subgroup.mem_top, iff_true]
  exact ⟨a, by rw [Algebra.norm_self]; rfl⟩

/-- Isomorphic finite field extensions have the same norm group in the ground field. -/
theorem _root_.AlgEquiv.normGroup_eq {K L M : Type*} [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M] [Module.Finite K L] [Module.Finite K M]
    (e : L ≃ₐ[K] M) : normGroup K L = normGroup K M := by
  ext a
  rw [mem_normGroup_iff, mem_normGroup_iff]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨Units.map e.toMonoidHom x, (Algebra.norm_eq_of_algEquiv e _).trans hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨Units.map e.symm.toMonoidHom x, (Algebra.norm_eq_of_algEquiv e.symm _).trans hx⟩

/-- Every unit is a norm in a finite extension of an algebraically closed field. -/
@[simp]
theorem normGroup_eq_top_of_isAlgClosed (K L : Type*) [Field K] [Field L] [Algebra K L]
    [IsAlgClosed K] [FiniteDimensional K L] : normGroup K L = ⊤ := by
  let e := AlgEquiv.ofBijective (Algebra.ofId K L)
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K))
  rw [e.symm.normGroup_eq, normGroup_self]

end TauCeti
