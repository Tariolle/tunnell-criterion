/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Prod
public import TauCeti.Algebra.Group.Equiv.Pi
public import Mathlib.Data.Finset.Pi
public import Mathlib.Data.Finset.Sum
public import TauCeti.LinearAlgebra.Matrix.Block
public import Mathlib.Logic.Equiv.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Logic.Equiv.Set
import TauCeti.Logic.Equiv.Set
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs


/-!
For `s : Set ι`, the submodule `Submodule.pi sᶜ (fun _ ↦ ⊥)` of `∀ i, M i` consists of the families
vanishing outside `s`, the `Pi` analogue of `Finsupp.supported`; such submodules for disjoint
supports meet in `⊥`, the families vanishing on `s` and those vanishing off `s` are complementary,
a submodule of `ι → R` containing the standard basis vector at each coordinate where it does not
vanish is complemented by the families vanishing there, and over a finite index type these
coordinate subspaces are compatible with base change along a ring map. This file also records the
linear splitting of a dependent product along a predicate on the indices, the extension of a linear
automorphism of `κ → M` to `ι → M` along an injective map `κ → ι`, the linear splittings of a
`Fin (n + 1)`-indexed product into its initial segment and its last coordinate and of a
`Fin (m + n)`-indexed product into its two blocks, and the
determinant of a coordinatewise endomorphism of a finite dependent product, which is used in
finite-product norm calculations, and rank–nullity for a surjection onto a finite dependent
product.

Finally, distinct sums and differences of standard coordinate vectors can be separated at a
coordinate where their difference is regular. In two of these separations the critical case is
one family being the negative of the other, so that their difference is `2` times a vector of
`±1`s; those two assume `2` is regular, while separating two unordered sums needs no such
hypothesis. These elementary facts are useful for identifying root spaces from their coordinate
weights.

* `Submodule.disjoint_pi_compl_bot_of_disjoint`: disjoint index sets give disjoint submodules of
  families vanishing outside them.
* `Submodule.isCompl_pi_bot_compl`: the families vanishing on `s` and those vanishing off `s`
  are complementary.
* `Submodule.isCompl_pi_univ_iff`: two products of submodules over all coordinates are
  complementary exactly when they are complementary at every coordinate.
* `Submodule.piEquivOfScalarAction`: when coordinate projections are scalar actions, every
  submodule of a finite product is the product of its coordinate submodules.
* `Submodule.span_image_map_pi_bot`: over a finite index type, the families vanishing on `J` with
  coefficients in `S` are spanned by the coordinatewise images under a ring map `R →+* S` of
  those with coefficients in `R`.
* `Submodule.isCompl_pi_bot_of_single_mem`: a submodule of `ι → R` containing `Pi.single i 1` at
  every coordinate `i` where it does not vanish is complemented by the families vanishing there.
* `LinearEquiv.piCongrLeft_apply_apply` and `LinearEquiv.piCongrLeft_single`: reindexing the
  coordinates along `e` reads the coordinate at `e i` from `i`, and moves a one-point family to
  the image coordinate.
* `LinearEquiv.piCongrLeft_symm_apply` and `LinearEquiv.piCongrLeft_trans`: the inverse of
  reindexing reads coordinates through the reindexing, and reindexing along two equivalences in
  turn is reindexing along their composite.
* `LinearEquiv.piFinSnoc`: the linear splitting of a tuple of length `n + 1` into its initial `n`
  coordinates and its last one, with `Fin.snoc` as its inverse.
* `LinearEquiv.piFinAppend`: the linear splitting of a tuple of length `m + n` into its first `m`
  and its last `n` coordinates, with `Fin.append` as its inverse.
* `LinearEquiv.coprod_linearCombination_comp_piFinAppend`: under `LinearEquiv.piFinAppend`, the
  linear combination with concatenated coefficients `Fin.append x y` splits as the sum of those
  with coefficients `x` and `y`.
* `Fin.snoc_zero_eq_single`: the tuple of length `n + 1` with vanishing initial segment is the
  one-point family `Pi.single` at the last index.
* `LinearEquiv.piExtendOfInjective`: a linear automorphism of `κ → M` extended along an injective
  map `κ → ι` to `ι → M`, fixing the coordinates outside the range.
* `LinearEquiv.piEquivPiSubtypeProd`: `Equiv.piEquivPiSubtypeProd` as a linear equivalence,
  splitting `∀ i, M i` into the factors indexed by `p` and by `¬p`.
* `LinearEquiv.piFinsetUnion`: `Equiv.piFinsetUnion` as a linear equivalence, gluing families on
  disjoint finite sets `s` and `t` into a family on `s ∪ t`.
* `LinearEquiv.piRestrictOfSubsingleton`: restricting a dependent product along an index-set
  inclusion `s ⊆ t` is a linear equivalence whenever all omitted factors are subsingletons.
* `LinearEquiv.conj_lsmul_eq_piMap`: conjugating by an `A`-linear equivalence onto a product
  turns the action of `a : A` into the coordinatewise action of `a` on the factors.
* `LinearMap.compLeft_single`: applying a linear map coordinatewise to the one-point family
  `Pi.single i x` gives the one-point family `Pi.single i (f x)`.
* `LinearMap.map_single_one_one_eq_sub`: a linear map on `Fin 2 → K` takes `Pi.single 1 1` to
  the difference of its values at `1` and at `Pi.single 0 1`.
* `LinearMap.eq_fintypeLinearCombination_single`,
  `LinearMap.injective_iff_linearIndependent_single`: a linear map out of `ι → R`, for finite `ι`,
  is the linear combination of its values at the standard basis vectors, and it is injective exactly
  when those values are linearly independent.
* `LinearMap.toMatrix_piMap`: in product bases, `LinearMap.piMap f` is block diagonal, including
  when its component maps have different source and target modules.
* `LinearMap.det_piMap`: the determinant of a coordinatewise endomorphism `LinearMap.piMap f` of a
  finite dependent product is the product of the determinants of its components.
* `Module.Basis.det_pi`: the determinant of a change between product bases is the product of the
  factor change-of-basis determinants.
* `TauCeti.finrank_linearMap_pi_eq_sum`: the finite rank of maps between finite dependent
  products is the sum of the ranks of the finite free component hom spaces.
* `TauCeti.finrank_pi_eq_finsum`: the finite rank of a dependent product over an arbitrary index
  type with only finitely many nontrivial finite free factors is the `finsum` of their ranks.
* `LinearMap.sum_finrank_add_finrank_ker_of_surjective`: rank–nullity for a surjection from a
  finite-dimensional space onto a finite dependent product, whose factors are then finite
  (`LinearMap.finite_of_surjective_pi`).
* `TauCeti.exists_isRegular_single_sub_single_sub`: an ordered difference of standard coordinate
  vectors on two different coordinates and any other ordered difference differ regularly at some
  coordinate.
* `TauCeti.exists_isRegular_single_add_single_sub`: a sum of standard coordinate vectors on two
  different coordinates and a sum with a different unordered index pair differ regularly at some
  coordinate.
* `TauCeti.exists_isRegular_neg_single_add_single_sub_single_add_single`: a negative coordinate
  sum and a coordinate sum differ regularly at some coordinate.
* `TauCeti.coordEq`, `TauCeti.coordEq_eq_ker`, `TauCeti.mem_coordEq_iff`,
  `TauCeti.eq_or_eq_of_coordEq_eq`, and `TauCeti.injective_of_forall_proj_sub_proj_ne_zero`: the
  coordinate-equality hyperplane `{v | v a = v b}` and coordinate-difference injectivity.
* `TauCeti.piMatrixLinearEquiv`: the `R`-linear equivalence flattening a family of matrices
  `(i : ι) → Matrix (κ i) (μ i) α` to `(Σ i, κ i × μ i) → α`.
-/

namespace Submodule

end Submodule

namespace LinearEquiv

section FinSnoc

variable (R : Type*) [Semiring R] {n : ℕ} (M : Fin (n + 1) → Type*)
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

end FinSnoc

section FinAppend

variable (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] (m n : ℕ)

end FinAppend

section ExtendOfInjective

variable {R M ι κ : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {f : κ → ι}

/-- Extends a linear automorphism `e` of `κ → M` along an injective map `f : κ → ι` to a linear
automorphism of `ι → M`, acting by `e` on the coordinates in the range of `f`
(`piExtendOfInjective_apply_apply`) and fixing the others (`piExtendOfInjective_apply_of_notMem`).
It splits `ι → M` as `(κ → M) × ((Set.range f)ᶜ → M)` along `Equiv.ofInjectiveSumCompl` and
applies `e` to the first factor. -/
public noncomputable def piExtendOfInjective (e : (κ → M) ≃ₗ[R] (κ → M)) (hf : f.Injective) :
    (ι → M) ≃ₗ[R] (ι → M) :=
  let L := funCongrLeft R M (Equiv.ofInjectiveSumCompl f hf) ≪≫ₗ sumArrowLequivProdArrow _ _ R M
  L ≪≫ₗ e.prodCongr (.refl R _) ≪≫ₗ L.symm

/-- The extension of `e` along `f` acts by `e` on the coordinates in the range of `f`. -/
@[simp]
public theorem piExtendOfInjective_apply_apply (e : (κ → M) ≃ₗ[R] (κ → M)) (hf : f.Injective)
    (x : ι → M) (k : κ) :
    e.piExtendOfInjective hf x (f k) = e (x ∘ f) k := by
  -- The first factor of the split of `x` is `x ∘ f`.
  have h : (sumArrowLequivProdArrow κ _ R M
      (LinearMap.funLeft R M (Equiv.ofInjectiveSumCompl f hf) x)).1 = x ∘ f := by
    ext k'
    simp [LinearMap.funLeft_apply]
  simp [piExtendOfInjective, funCongrLeft_apply, LinearMap.funLeft_apply, h]

/-- The extension of `e` along `f` fixes the coordinates outside the range of `f`. -/
@[simp]
public theorem piExtendOfInjective_apply_of_notMem (e : (κ → M) ≃ₗ[R] (κ → M))
    (hf : f.Injective) (x : ι → M) {i : ι} (hi : i ∉ Set.range f) :
    e.piExtendOfInjective hf x i = x i := by
  lift i to ↥(Set.range f)ᶜ using hi
  simp [piExtendOfInjective, funCongrLeft_apply, LinearMap.funLeft_apply]


end ExtendOfInjective

variable (R : Type*) {ι : Type*} [Semiring R] (p : ι → Prop) [DecidablePred p] (M : ι → Type*)
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

section FinsetUnion

variable [DecidableEq ι] {s t : Finset ι}

end FinsetUnion

section RestrictOfSubsingleton

end RestrictOfSubsingleton

end LinearEquiv

namespace LinearMap

/-- In the product bases `Pi.basis b` and `Pi.basis c`, the coordinatewise linear map
`LinearMap.piMap f` has the block-diagonal matrix whose blocks are the matrices of the `f i`.
The source and target modules, and hence the row and column index types of each block, may
differ. -/
public theorem toMatrix_piMap {R ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    {M N : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)] {κ κ' : ι → Type*}
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    [∀ i, Finite (κ' i)]
    (b : ∀ i, Module.Basis (κ i) R (M i)) (c : ∀ i, Module.Basis (κ' i) R (N i))
    (f : ∀ i, M i →ₗ[R] N i) :
    toMatrix (Pi.basis b) (Pi.basis c) (piMap f) =
      Matrix.blockDiagonal' fun i ↦ toMatrix (b i) (c i) (f i) := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [toMatrix_apply', Pi.basis_apply, Matrix.blockDiagonal'_apply]
  split_ifs with h
  · subst h
    simp
  · simp [h]

/-- The determinant of the coordinatewise endomorphism `LinearMap.piMap f` of a finite dependent
product of finite free modules is the product of the determinants of the `f i`. This is the
dependent-family version of Mathlib's `LinearMap.det_pi`. -/
@[simp]
public theorem det_piMap {R ι : Type*} [CommRing R] [Fintype ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i, Module.Free R (M i)]
    [∀ i, Module.Finite R (M i)] (f : ∀ i, M i →ₗ[R] M i) :
    (piMap f).det = ∏ i, (f i).det := by
  classical
  let b (i : ι) := Module.Free.chooseBasis R (M i)
  rw [← det_toMatrix (Pi.basis b), toMatrix_piMap b b, Matrix.det_blockDiagonal']
  exact Finset.prod_congr rfl fun i _ ↦ det_toMatrix (b i) (f i)

section Columns

variable {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [DecidableEq ι]

end Columns

end LinearMap

namespace Module.Basis

end Module.Basis

namespace TauCeti

variable {K ι : Type*} [Ring K] [DecidableEq ι]

section MatrixCoordinates

variable (R : Type*) [Semiring R] {ι : Type*} (κ μ : ι → Type*) (α : Type*)
  [AddCommMonoid α] [Module R α]

end MatrixCoordinates

section CoordEq

end CoordEq

end TauCeti
