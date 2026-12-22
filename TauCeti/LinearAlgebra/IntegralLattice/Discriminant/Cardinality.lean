/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.IndexNSmul
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Group
public import TauCeti.LinearAlgebra.IntegralLattice.Gram
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.RingTheory.Int.Basic


/-!
For a nondegenerate integral lattice `L`, the order of its discriminant group is the absolute
value of any Gram determinant:

```text
```

The proof uses Mathlib's quotient-cardinality theorem for full-rank free `ℤ`-submodules.  Given
a carrier basis `b`, the corresponding bilinear dual basis is a basis of `Lᵛ`, while `b` itself
gives a basis of the copy of `L` inside `Lᵛ`.  The change-of-basis matrix between them is the
Gram matrix of `b`: the coefficient of `b j` along the dual vector indexed by `i` is
`B(b j, b i)`, which equals `B(b i, b j)` by symmetry.

* `TauCeti.IntegralLattice.dualCarrierBasis_toMatrix_carrierInDualBasis`: the associated
  change-of-basis matrix is the Gram matrix.
* `TauCeti.IntegralLattice.natCard_discriminantGroup_eq_natAbs_gramDet`: the basis-relative
  cardinality formula.
* `TauCeti.IntegralLattice.natCard_discriminantGroup`: the discriminant-group cardinality is the
  lattice discriminant.
* `TauCeti.IntegralLattice.natCard_discriminantGroup_ofGramMatrix`: the formula for a lattice
  constructed from an integral symmetric matrix.
* `TauCeti.IntegralLattice.inv_smul_mem_carrier_of_forall_dvd`: for `p` prime to `det L`, a vector
  pairing into `pℤ` with all of `L` lies in `p L`.
* `TauCeti.IntegralLattice.exists_isCoprime_integralForm`: for a prime `p` prime to `det L`, a
  vector outside `p L` pairs with some lattice vector coprimely to `p`.
* `TauCeti.IntegralLattice.natCard_discriminantGroup_dvd_pow_finrank` and
  `TauCeti.IntegralLattice.exists_mem_dualCarrier_eq_nsmul`: a discriminant group killed by `n`
  has order dividing `n^r`, `r` the rank, and if the order is `n^r` then `L = nLᵛ`.

* W. Ebeling, *Lattices and Codes*, Chapter 1.
-/

public section

open Module

namespace TauCeti.IntegralLattice

universe u v

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

open Classical in
/-- The change-of-basis matrix from the dual basis to the embedded carrier basis is the Gram
matrix. -/
theorem dualCarrierBasis_toMatrix_carrierInDualBasis (L : IntegralLattice V)
    [L.IsNondegenerate] {ι : Type v} [Finite ι]
    (b : Basis ι ℤ L) :
    (L.dualCarrierBasis b).toMatrix
        ((↑) ∘ L.carrierInDualBasis b) = L.gramMatrix b := by
  ext i j
  rw [Basis.toMatrix_apply]
  apply Int.cast_injective (α := ℚ)
  rw [L.intCast_gramMatrix_apply]
  simp only [L.dualCarrierBasis_repr, Function.comp_apply, Basis.dualBasis_repr,
    L.dualPairingEquiv_cast, coe_carrierInDualBasis_apply]
  exact L.isSymm.eq _ _

open Classical in
/-- The determinant of the carrier basis inside the dual basis is the signed Gram determinant. -/
theorem dualCarrierBasis_det_carrierInDualBasis (L : IntegralLattice V)
    [L.IsNondegenerate] {ι : Type v} [Fintype ι]
    (b : Basis ι ℤ L) :
    (L.dualCarrierBasis b).det ((↑) ∘ L.carrierInDualBasis b) = L.gramDet b := by
  rw [Basis.det_apply, L.dualCarrierBasis_toMatrix_carrierInDualBasis b, L.gramDet_def]

open Classical in
/-- The discriminant group has cardinality equal to the absolute value of the Gram determinant in
any carrier basis. For a degenerate lattice both sides are `0`: the discriminant group is
infinite, so its cardinality is `0`. -/
theorem natCard_discriminantGroup_eq_natAbs_gramDet (L : IntegralLattice V)
    {ι : Type v} [Fintype ι] (b : Basis ι ℤ L) :
    Nat.card L.DiscriminantGroup = (L.gramDet b).natAbs := by
  by_cases h : L.form.Nondegenerate
  · let _ : L.IsNondegenerate := ⟨h⟩
    rw [← L.dualCarrierBasis_det_carrierInDualBasis b]
    exact (Submodule.natAbs_det_basis_change (L.dualCarrierBasis b) L.carrierInDual
      (L.carrierInDualBasis b)).symm
  · have hinf : Infinite L.DiscriminantGroup :=
      not_finite_iff_infinite.mp fun hfin ↦ h (L.finite_discriminantGroup_iff_nondegenerate.mp hfin)
    rw [Nat.card_eq_zero_of_infinite, ← L.discriminant_eq_natAbs_gramDet b,
      (L.discriminant_eq_zero_iff).mpr h]

/-- **The order of the discriminant group is the lattice discriminant.** For a degenerate lattice
both sides are `0`: the discriminant group is infinite, so its cardinality is `0`. -/
theorem natCard_discriminantGroup (L : IntegralLattice V) :
    Nat.card L.DiscriminantGroup = L.discriminant := by
  classical
  rw [L.natCard_discriminantGroup_eq_natAbs_gramDet (Module.Free.chooseBasis ℤ L),
    L.discriminant_eq_natAbs_gramDet (Module.Free.chooseBasis ℤ L)]

/-! ## Discriminant groups killed by `n` -/

section Torsion

variable (L : IntegralLattice V) [L.IsNondegenerate] (n : ℕ)

end Torsion

end TauCeti.IntegralLattice
