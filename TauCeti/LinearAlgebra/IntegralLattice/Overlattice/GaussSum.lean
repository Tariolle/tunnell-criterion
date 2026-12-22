/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.FiniteBilinearModule.Orthogonal.GaussSum
public import TauCeti.LinearAlgebra.IntegralLattice.Overlattice.OrthogonalQuotient.Quadratic
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import TauCeti.LinearAlgebra.IntegralLattice.Gram
public import TauCeti.LinearAlgebra.IntegralLattice.Overlattice.Isotropic
public import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Cardinality
public import TauCeti.LinearAlgebra.IntegralLattice.Dual.Finiteness
public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Basic
public import Mathlib.GroupTheory.Torsion
public import Mathlib.LinearAlgebra.Basis.Fin
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Int.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Even
public import TauCeti.LinearAlgebra.IntegralLattice.Signature
public import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Sum
public import TauCeti.LinearAlgebra.IntegralLattice.Scaling
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Restriction
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.RingTheory.Int.Basic


/-!
For even nondegenerate lattices `L ≤ M` in the same rational quadratic space, the Gauss
sums of their discriminant forms satisfy `G(q_L) = [M : L] G(q_M)`. Their Gauss-sum
invariants are consequently equal. The discriminant form of `M` is the orthogonal
quotient along the quadratic-isotropic subgroup `M / L`, so these are applications of
isotropic reduction to the canonical discriminant modules.

The invariance permits comparisons of discriminant Gauss sums through even overlattices
without changing the rational quadratic space, as needed when comparing them to signature.
Read from the other side, it says that restricting an even lattice to a full sublattice
(`TauCeti.IntegralLattice.restrictFull`) does not change the Gauss-sum invariant.
No definiteness hypothesis is required.

* V. V. Nikulin, *Integral symmetric bilinear forms and some of their applications*, §1.4.
* J. Milnor and D. Husemoller, *Symmetric Bilinear Forms*, Appendix 4.
-/

public section

namespace TauCeti.IntegralLattice.IntermediateCarrier

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
  {L : IntegralLattice V} [L.IsNondegenerate] {M : L.IntermediateCarrier}

/-- Passing to an even overlattice preserves the Gauss-sum invariant of the discriminant
quadratic form. -/
@[simp]
theorem gaussSign_discriminantQuadraticModule (hL : L.IsEven) (hM : IsEven M) :
    (hM.isIntegral.toIntegralLattice.discriminantQuadraticModule
      hM.isEven_toIntegralLattice).gaussSign = (L.discriminantQuadraticModule hL).gaussSign := by
  rw [(discriminantOrthogonalQuotientIsometry hL hM).gaussSign_eq]
  exact (L.discriminantQuadraticModule hL).gaussSign_orthogonalQuotient
    (L.isNondegenerate_discriminantQuadraticModule hL)
    ((isEven_iff_isIsotropic_discriminantSubgroup hL M).mp hM)

end TauCeti.IntegralLattice.IntermediateCarrier

namespace TauCeti.IntegralLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Passing to a full sublattice preserves the Gauss-sum invariant of the discriminant quadratic
form of an even nondegenerate lattice. -/
@[simp]
theorem gaussSign_discriminantQuadraticModule_restrictFull (L : IntegralLattice V)
    [L.IsNondegenerate] (hL : L.IsEven) (N : Submodule ℤ V) (hN : N ≤ L.carrier)
    [N.IsFullLattice ℚ] :
    ((L.restrictFull N hN).discriminantQuadraticModule (isEven_restrictFull hL N hN)).gaussSign =
      (L.discriminantQuadraticModule hL).gaussSign := by
  set K := L.restrictFull N hN
  have hle : K.carrier ≤ L.carrier := by rwa [restrictFull_carrier]
  have hform : L.form = K.form := (restrictFull_form _ _ _).symm
  have hM := L.isEven_toIntermediateCarrier hform hle hL
  have hLM := L.toIntegralLattice_toIntermediateCarrier hform hle hM.isIntegral
  rw [← IntermediateCarrier.gaussSign_discriminantQuadraticModule _ hM,
    ((Isometry.ofEq hLM).discriminantQuadraticIsometry hM.isEven_toIntegralLattice).gaussSign_eq]

end TauCeti.IntegralLattice
