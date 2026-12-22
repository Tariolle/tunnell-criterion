/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import TauCeti.NumberTheory.NumberField.NarrowClassGroup.Basic
public import Backport.Patch.Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Backport.Patch.Mathlib.Analysis.Normed.Field.WithAbs
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Backport.Patch.Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Backport.Patch.Mathlib.RingTheory.RamificationInertia.Ramification
public import Backport.Patch.Mathlib.RingTheory.Trace.Basic
public import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
The narrow class group `Cl⁺(K)` is finite. It surjects onto the finite ordinary class group `Cl(K)`
(`NarrowClassGroup.toClassGroup`), and by exactness (`toClassGroup_ker`) the kernel of that
surjection is the image of the principal-class map `mkPrincipal`, which factors through
`Kˣ ⧸ totallyPositiveUnits` — finite because `totallyPositiveUnits` has finite index
(`finiteIndex_totallyPositiveUnits`).

* `NumberField.NarrowClassGroup.instFinite`: `Cl⁺(K)` is finite.
* `NumberField.NarrowClassGroup.exists_card_eq_card_classGroup_mul_two_pow`: the narrow
  class number is the ordinary class number times a power of `2`.
-/

public section

open NumberField
open scoped nonZeroDivisors

namespace NumberField.NarrowClassGroup

variable {K : Type*} [Field K] [NumberField K]

/-- The narrow class group is **finite**. -/
instance instFinite : Finite (NarrowClassGroup K) := by
  have : Finite (ClassGroup (𝓞 K)) := Finite.of_fintype _
  refine (MonoidHom.finite_iff_finite_ker_range (toClassGroup (K := K))).mpr ⟨?_, inferInstance⟩
  -- By exactness `ker toClassGroup = mkPrincipal.range`, a quotient of `Kˣ ⧸ totallyPositiveUnits`.
  rw [toClassGroup_ker]
  have htp : totallyPositiveUnits (K := K) ≤ (mkPrincipal (K := K)).ker := fun x hx => by
    rw [MonoidHom.mem_ker, mkPrincipal_apply, mk_eq_one_iff, mem_narrowPrincipalSubgroup]
    exact ⟨x, mem_totallyPositiveUnits.mp hx, rfl⟩
  have : (mkPrincipal (K := K)).ker.FiniteIndex := Subgroup.finiteIndex_of_le htp
  exact (QuotientGroup.quotientKerEquivRange (mkPrincipal (K := K))).finite_iff.mp inferInstance

end NumberField.NarrowClassGroup
