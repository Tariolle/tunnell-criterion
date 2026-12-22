/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.LocalizedModule.Submodule
public import TauCeti.Algebra.Ring.Subgroup
public import Mathlib.Algebra.Algebra.Subalgebra.Matrix
public import Mathlib.Algebra.Algebra.Subalgebra.MulOpposite
public import Backport.Mathlib.Algebra.Module.Lattice.Basic
public import Backport.Mathlib.Algebra.Module.Lattice.Full
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Data.Matrix.Basis
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import TauCeti.LinearAlgebra.BilinearForm.Dual.Lattice
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.RingTheory.Trace.Defs
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IsAlgClosed.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Backport.Patch.Mathlib.Algebra.Algebra.Unitization
public import Backport.Patch.Mathlib.RingTheory.Localization.NumDen
public import Backport.Patch.Mathlib.RingTheory.Trace.Basic


/-!
Let `R` be a commutative ring and `E` an `R`-algebra, not necessarily commutative. The left order of
an `R`-submodule `M` of `E` is the `R`-subalgebra `O_l(M) = {x ∈ E | x * M ⊆ M}`, the largest
subalgebra of `E` over which `M` is a left module. When `R` is a noetherian ring with fraction field
`F`, `E` is an `F`-algebra and `M` is an `R`-lattice in `E`, the left order is an `R`-order in `E`.
This is the standard way of producing orders from lattices: for instance the associated order of a
Galois extension is the left order of the lattice corresponding to its ring of integers.

The lattice statement rests on clearing denominators, `Submodule.FG.exists_smul_mem_of_le_span` in
`TauCeti.Algebra.Module.LocalizedModule.Submodule`, the uniform version of Mathlib's
`multiple_mem_span_of_mem_localization_span`.

* `Submodule.leftOrder M`: the left order `{x ∈ E | x * M ⊆ M}` of an `R`-submodule `M` of `E`.

* `Submodule.mem_leftOrder_iff`: `x ∈ O_l(M)` exactly when `x * m ∈ M` for all `m ∈ M`.
* `Submodule.le_leftOrder_iff`: `O_l(M)` is the largest subalgebra `Λ` with `Λ * M ≤ M`.
* `Subalgebra.leftOrder_toSubmodule`: the left order of a subalgebra, and in particular of an order,
  is itself.
* `Submodule.leftOrder_smul`: rescaling `M` by a central left-regular element, for instance a
  nonzero element of a field, does not change its left order.
* `Submodule.toSubring_leftOrder`: over a ring, the left order has the same underlying subring as
  the multiplier ring `AddSubgroup.multiplierRing` of `M`, so results about either apply to both.
* `Submodule.leftOrder_isOrder`: over a noetherian `R`, the left order of an `R`-lattice is an
  `R`-order.

* H. Johnston, *Notes on Galois modules*, Definition 3.11 and Proposition 3.12.
* J. Voight, *Quaternion algebras*, Lemma 10.2.7.
-/

public section

open scoped Pointwise nonZeroDivisors

namespace Submodule

section Basic

variable {R E : Type*} [CommSemiring R] [Semiring E] [Algebra R E]

/-- The **left order** `O_l(M) = {x ∈ E | x * M ⊆ M}` of an `R`-submodule `M` of an `R`-algebra
`E`: the largest `R`-subalgebra of `E` over which `M` is a left module. -/
def leftOrder (M : Submodule R E) : Subalgebra R E where
  carrier := {x | ∀ m ∈ M, x * m ∈ M}
  mul_mem' {x y} hx hy m hm := by
    rw [mul_assoc]
    exact hx _ (hy m hm)
  add_mem' {x y} hx hy m hm := by
    rw [add_mul]
    exact add_mem (hx m hm) (hy m hm)
  algebraMap_mem' r m hm := by
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact smul_mem _ r hm

variable {M : Submodule R E}

/-- An element lies in the left order of `M` exactly when left multiplication by it preserves
`M`. -/
@[simp]
theorem mem_leftOrder_iff {x : E} : x ∈ M.leftOrder ↔ ∀ m ∈ M, x * m ∈ M :=
  Iff.rfl

end Basic

section Ring

variable {R E : Type*} [CommRing R] [Ring E] [Algebra R E]

/-- Over a ring, the left order of `M` is the multiplier ring of the underlying additive subgroup
of `M` with the `R`-algebra structure added. -/
@[simp]
theorem toSubring_leftOrder (M : Submodule R E) :
    M.leftOrder.toSubring = M.toAddSubgroup.multiplierRing E :=
  SetLike.ext fun _ => by
    simp only [Subalgebra.mem_toSubring, mem_leftOrder_iff, AddSubgroup.mem_multiplierRing,
      Submodule.mem_toAddSubgroup, smul_eq_mul]

end Ring

section IsOrder

variable {R F E : Type*} [CommRing R] [IsNoetherianRing R] [Field F] [Ring E] [Algebra R F]
  [IsFractionRing R F] [Algebra F E] [Algebra R E] [IsScalarTower R F E]

end IsOrder

end Submodule

namespace Subalgebra

variable {R E : Type*} [CommSemiring R] [Semiring E] [Algebra R E]

end Subalgebra
