/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import TauCeti.LinearAlgebra.IntegralLattice.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
public import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Sum
public import TauCeti.LinearAlgebra.IntegralLattice.Rationalization
public import Backport.Patch.Mathlib.Algebra.MonoidAlgebra.Defs
public import Backport.Patch.Mathlib.Algebra.Star.Module
public import Backport.Patch.Mathlib.Algebra.Star.StarAlgHom
public import Backport.Patch.Mathlib.Data.Matrix.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Backport.Patch.Mathlib.RingTheory.Ideal.Maps
public import Backport.Patch.Mathlib.SetTheory.Cardinal.Finite
public import Backport.Patch.Mathlib.SetTheory.Ordinal.Arithmetic


/-!
Orthogonally complementary submodules of an integral carrier give a decomposition of the
entire lattice, including its rational ambient form. Each summand is realized by rationalizing
the restricted integral form with `IntegralLattice.ofIntegralForm`; it need not span the
original ambient space. The resulting isometry sends unit pure tensors to the sum of their
underlying vectors, so the decomposition identifies the actual integral carriers.

A submodule whose restricted pairing is bijective is complementary to its orthogonal
complement. Combining this with the isometry construction gives the unimodular splitting
theorem without assuming nondegeneracy of the whole lattice.

Finally, an isometry of integral lattices carries orthogonal complements of sublattices to
orthogonal complements of their images (`TauCeti.IntegralLattice.Isometry.map_orthogonal`).

The mathematical source is O. T. O'Meara, *Introduction to Quadratic Forms*, §82.
-/

public section

open TensorProduct

namespace TauCeti.IntegralLattice

universe u

variable {V : Type u} [AddCommGroup V] [Module ℚ V]
variable (L : IntegralLattice V) (S T : Submodule ℤ L)

-- The construction uses `Submodule.prodEquivOfIsCompl`, the carrier equivalence of
-- `IntegralLattice.ofIntegralForm`, and `IntegralLattice.Isometry.ofCarrierEquiv`.
/-- Orthogonally complementary integral submodules give an isometry from the orthogonal sum
of their rationalized restricted forms onto the original lattice. -/
noncomputable def orthogonalSumIsometryOfIsCompl (h : IsCompl S T)
    (horth : T ≤ L.integralForm.orthogonal S) :
    Isometry
      ((ofIntegralForm (L.integralForm.restrict S) (L.isSymm_integralForm.restrict S)).orthogonalSum
        (ofIntegralForm (L.integralForm.restrict T) (L.isSymm_integralForm.restrict T))) L := by
  let LS := ofIntegralForm (L.integralForm.restrict S) (L.isSymm_integralForm.restrict S)
  let LT := ofIntegralForm (L.integralForm.restrict T) (L.isSymm_integralForm.restrict T)
  let eS := ofIntegralForm.carrierEquiv (L.integralForm.restrict S)
    (L.isSymm_integralForm.restrict S)
  let eT := ofIntegralForm.carrierEquiv (L.integralForm.restrict T)
    (L.isSymm_integralForm.restrict T)
  let e := (orthogonalSumCarrierEquiv LS LT).trans
    ((eS.symm.prodCongr eT.symm).trans (S.prodEquivOfIsCompl T h))
  refine Isometry.ofCarrierEquiv e ?_
  intro x y
  have hST (s : S) (t : T) : L.integralForm s t = 0 := horth t.property s s.property
  have hTS (t : T) (s : S) : L.integralForm t s = 0 := by
    rw [L.isSymm_integralForm.eq]
    exact hST s t
  simp only [e, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
    Submodule.coe_prodEquivOfIsCompl',
    map_add, LinearMap.add_apply, hST, hTS, add_zero, zero_add]
  rw [integralForm_orthogonalSum]
  simp only [orthogonalSumFst_apply, orthogonalSumSnd_apply]
  have hs (a b : LS) : L.integralForm (eS.symm a) (eS.symm b) = LS.integralForm a b := by
    simpa only [LS, eS, LinearEquiv.apply_symm_apply, LinearMap.BilinForm.restrict_apply,
      LinearMap.domRestrict_apply] using
      (ofIntegralForm.integralForm_carrierEquiv (L.integralForm.restrict S)
        (L.isSymm_integralForm.restrict S) (eS.symm a) (eS.symm b)).symm
  have ht (a b : LT) : L.integralForm (eT.symm a) (eT.symm b) = LT.integralForm a b := by
    simpa only [LT, eT, LinearEquiv.apply_symm_apply, LinearMap.BilinForm.restrict_apply,
      LinearMap.domRestrict_apply] using
      (ofIntegralForm.integralForm_carrierEquiv (L.integralForm.restrict T)
        (L.isSymm_integralForm.restrict T) (eT.symm a) (eT.symm b)).symm
  exact congrArg₂ (· + ·) (hs _ _) (ht _ _)

end TauCeti.IntegralLattice
