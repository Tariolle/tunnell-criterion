/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.PID
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.LinearAlgebra.Dual.Basis
public import TauCeti.LinearAlgebra.Basis.SumCoords
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.Submodule.Invariant
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.CategoryTheory.Preadditive.Opposite
public import Mathlib.RingTheory.Finiteness.Small
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Rep.Res
public import TauCeti.RepresentationTheory.Subrepresentation
public import TauCeti.RepresentationTheory.Rep.OfMulAction
public import TauCeti.RepresentationTheory.Rep.TensorShortExact
public import Backport.Patch.Mathlib.RepresentationTheory.Invariants


/-!
For a monoid action on `X`, the augmentation subrepresentation of `k[X]` consists of the vectors
whose coefficients sum to zero. For a group action on finite `X`, the sum of the standard basis
vectors spans an invariant subrepresentation, called the invariant line. Both constructions are
defined over any semiring. If `X` is nonempty, the invariant line is equivalent to the trivial
representation on `k`: every coordinate of a vector in the line is its scalar coefficient.

Over a ring, the coefficient sum is a morphism from the permutation representation to the
trivial representation. When `X` is nonempty its kernel inclusion gives the short exact sequence
`0 → ker(sum) → k[X] → k → 0`, whether or not it splits equivariantly.

For finite `X` over a ring satisfying the strong rank condition, the augmentation subrepresentation
has rank `|X| - 1`.
Over any ring where `|X|` is a unit, the invariant line complements it. The equivalence
`TauCeti.ofMulActionEquivProdAugmentation` expresses this splitting: its first component is the
average of the coefficients, and its second subtracts that multiple of the sum of the standard
basis. For empty `X`, both subrepresentations are zero and are still complementary.

Over a field, the character of the augmentation subrepresentation is the character of the induced
free-module action minus the trivial character, provided `X` is finite and nonempty. The identity
holds even when the characteristic divides `|X|`, so the invariant line is not a complement.
Likewise its characteristic polynomial times `X - 1` is the characteristic polynomial on `k[X]`.
These constructions underlie the standard representation of the symmetric group.

* `TauCeti.augmentationSubrepresentation`: the kernel of the coefficient sum.
* `TauCeti.permutationAugmentation`: the coefficient sum as a representation morphism.
* `TauCeti.permutationAugmentationSequence_shortExact`: the augmentation sequence is short exact
  when the permutation set is nonempty.
* `TauCeti.permutationSum` and `TauCeti.invariantLine`: the sum of the standard basis and its span.
* `TauCeti.invariantLineEquivTrivial`: the invariant line as the trivial representation on `k`.
* `TauCeti.isCompl_invariantLine_augmentationSubrepresentation_iff`: the two subrepresentations
  are complementary exactly when `X` is empty or its cardinality is a unit in the coefficient ring.
* `TauCeti.ofMulActionEquivProdAugmentation`: the explicit splitting as trivial plus augmentation.
* `TauCeti.augmentationProjectionOfIsUnit`: the equivariant projection onto the augmentation
  subrepresentation along the invariant line.
* `TauCeti.augmentationLinearCombination`: the combinations `∑ₓ cₓ • s x` of a family `s`, with
  coefficients summing to zero; `TauCeti.range_augmentationLinearCombination` shows that they are
  all combinations of `s` when `s` sums to zero and `|X|` is a unit.
* `TauCeti.dualRestrict_augmentationSubrepresentation_eq_zero_iff`: the linear forms vanishing on
  the augmentation subrepresentation are the multiples of the coefficient sum.
* `TauCeti.finrank_augmentationSubrepresentation`: the dimension is `|X| - 1`.
* `TauCeti.character_augmentationSubrepresentation`: the character is the free-module character
  minus `1`.
* `TauCeti.charpoly_augmentationSubrepresentation_mul_X_sub_one`: the characteristic polynomial
  times `X - 1` is the free-module characteristic polynomial.

The augmentation is `Module.Basis.sumCoords` for `MonoidAlgebra.basis X k`. This linear map
requires no multiplication on `X`, unlike the ring homomorphism augmenting a monoid algebra.
The two maps agree when `X` is a monoid: both send `single x a` to `a`.

* J.-P. Serre, *Linear Representations of Finite Groups*, §2.3.
-/

public section

namespace TauCeti

open CategoryTheory

/-! ### The augmentation subrepresentation -/

section Subrep

variable (k : Type*) [Semiring k] (G X : Type*) [Monoid G] [MulAction G X]

/-- The coefficient sum is invariant under the induced action on the free module. -/
@[simp]
theorem sumCoords_basis_ofMulAction (g : G) (v : MonoidAlgebra k X) :
    (MonoidAlgebra.basis X k).sumCoords (Representation.ofMulAction k G X g v) =
      (MonoidAlgebra.basis X k).sumCoords v := by
  have hcoeff : (Representation.ofMulAction k G X g v).coeff =
      Finsupp.mapDomain (g • ·) v.coeff := by
    simp [Representation.ofMulAction_def]
  have hrepr (w : MonoidAlgebra k X) : (MonoidAlgebra.basis X k).repr w = w.coeff := rfl
  simp only [Module.Basis.coe_sumCoords, hrepr, hcoeff]
  exact Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)

/-- The **augmentation subrepresentation** of `k[X]`: the elements whose coefficients sum to
zero. -/
noncomputable def augmentationSubrepresentation :
    Subrepresentation (Representation.ofMulAction k G X) where
  toSubmodule := LinearMap.ker (MonoidAlgebra.basis X k).sumCoords
  apply_mem_toSubmodule g v hv := by
    simpa only [LinearMap.mem_ker, sumCoords_basis_ofMulAction] using hv

@[simp]
theorem toSubmodule_augmentationSubrepresentation :
    (augmentationSubrepresentation k G X).toSubmodule =
      LinearMap.ker (MonoidAlgebra.basis X k).sumCoords :=
  -- `(rfl)`, not `rfl`: the body of `augmentationSubrepresentation` is not `@[expose]`d, so this
  -- must not be inferred `@[defeq]`.
  (rfl)

variable {k G X}

@[simp]
theorem mem_augmentationSubrepresentation_iff {v : MonoidAlgebra k X} :
    v ∈ augmentationSubrepresentation k G X ↔ (MonoidAlgebra.basis X k).sumCoords v = 0 :=
  Iff.rfl

end Subrep

section AugmentationMap

universe u

variable (k : Type u) [Ring k] (G : Type*) (X : Type u) [Monoid G] [MulAction G X]

/-- The coefficient sum as a morphism from the permutation representation to the trivial
representation on the scalars. -/
noncomputable def permutationAugmentation :
    Rep.ofMulAction k G X ⟶ Rep.trivial k G k :=
  Rep.ofHom <| LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (MonoidAlgebra.basis X k).sumCoords fun g v => sumCoords_basis_ofMulAction k G X g v

/-- The permutation augmentation evaluates to the sum of the coefficients. -/
@[simp]
theorem permutationAugmentation_apply (v : MonoidAlgebra k X) :
    (permutationAugmentation k G X).hom v = (MonoidAlgebra.basis X k).sumCoords v :=
  (rfl)

/-- For a nonempty permutation set, augmentation is surjective. -/
instance permutationAugmentation_epi [Nonempty X] : Epi (permutationAugmentation k G X) :=
  (Rep.epi_iff_surjective _).2 (MonoidAlgebra.basis X k).sumCoords_surjective

end AugmentationMap

section SubrepRing

variable {k : Type*} [Ring k] {G X : Type*} [Monoid G] [MulAction G X]

end SubrepRing

/-! ### Linear forms on the augmentation subrepresentation -/

section DualRestrict

variable {k : Type*} [CommRing k] {G X : Type*} [Monoid G] [MulAction G X]

end DualRestrict

/-! ### The augmentation sequence -/

section Sequence

universe u

variable (k : Type u) [Ring k] (G : Type*) (X : Type u) [Monoid G] [MulAction G X]

/-- The permutation augmentation sequence `ker(sum) → k[X] → k`. -/
noncomputable def permutationAugmentationSequence : ShortComplex (Rep k G) :=
  ShortComplex.mk (Rep.ofHom (augmentationSubrepresentation k G X).subtype)
    (permutationAugmentation k G X) (by
      ext v
      simpa [permutationAugmentation_apply k G X] using
        (mem_augmentationSubrepresentation_iff (k := k) (G := G)).mp v.property)

/-- The permutation augmentation sequence consists of the inclusion and coefficient sum. -/
theorem permutationAugmentationSequence_def :
    permutationAugmentationSequence k G X =
      ShortComplex.mk (Rep.ofHom (augmentationSubrepresentation k G X).subtype)
        (permutationAugmentation k G X) (by
          ext v
          simpa [permutationAugmentation_apply k G X] using
            (mem_augmentationSubrepresentation_iff (k := k) (G := G)).mp v.property) :=
  (rfl)

/-- The augmentation sequence on a nonempty permutation set is short exact. It need not
split equivariantly when the cardinality of the set is not invertible. -/
theorem permutationAugmentationSequence_shortExact [Nonempty X] :
    (permutationAugmentationSequence k G X).ShortExact := by
  rw [permutationAugmentationSequence_def]
  refine ShortComplex.ShortExact.mk' ((Rep.exact_iff_function_exact _).2 ?_)
    ((Rep.mono_iff_injective _).2 (augmentationSubrepresentation k G X).subtype_injective)
    (permutationAugmentation_epi k G X)
  intro v
  -- `Function.Exact` hides the range predicate; spell it out to use the kernel membership API.
  change (permutationAugmentation k G X).hom v = 0 ↔
    ∃ w, (augmentationSubrepresentation k G X).subtype w = v
  rw [permutationAugmentation_apply]
  have h := (MonoidAlgebra.basis X k).sumCoords.exact_subtype_ker_map v
  rw [← toSubmodule_augmentationSubrepresentation k G X] at h
  simpa only [Subrepresentation.coe_subtype, Set.mem_range, Submodule.coe_subtype] using h

end Sequence

/-! ### The invariant line -/

section PermutationSum

variable (k : Type*) [Semiring k] (X : Type*) [Fintype X]

variable {k X}

end PermutationSum

section InvariantLine

variable (k : Type*) [Semiring k] (G X : Type*) [Group G] [MulAction G X] [Fintype X]

variable {k G X}

end InvariantLine

/-! ### The invariant line as the trivial representation -/

section InvariantLineTrivial

variable (k : Type*) [Semiring k] (G X : Type*) [Group G] [MulAction G X] [Fintype X]
  [Nonempty X]

end InvariantLineTrivial

/-! ### The dimension of the augmentation subrepresentation -/

section Dimension

variable {k : Type*} [Ring k] [StrongRankCondition k] {G X : Type*}
  [Monoid G] [MulAction G X] [Fintype X]

end Dimension

/-! ### The splitting -/

section RingScalars

variable (k : Type*) [Ring k] (G X : Type*) [Group G] [MulAction G X] [Fintype X]

variable {k G X}

/-! ### The splitting as trivial plus augmentation -/

section Splitting

variable (k G X)

end Splitting

end RingScalars

/-! ### Linear combinations with coefficients summing to zero -/

section LinearCombination

variable (k : Type*) [CommSemiring k] (G : Type*) {X M : Type*} [Monoid G] [MulAction G X]
  [AddCommMonoid M] [Module k M]

variable {k G}

end LinearCombination

section Field

variable {k : Type*} [Field k] {G X : Type*} [Monoid G] [MulAction G X]

/-! ### The character of the augmentation subrepresentation -/

end Field

end TauCeti

namespace MulActionHom

universe u

open CategoryTheory

end MulActionHom
