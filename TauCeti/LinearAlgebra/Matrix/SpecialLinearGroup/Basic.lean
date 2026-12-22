/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

-- Non-public: the general linear version of `vecMul_eq_iff_eq_vecMul_inv` is used only in a proof.

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Complement
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.GroupTheory.Index.Basic
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Lift
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.ZMod.QuotientRing
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Congruence.Reduction
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Conjugation
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.RingTheory.Int.Basic


/-!
The natural reduction map `SL(n, ℤ) → SL(n, ℤ/dℤ)` is surjective for every finite matrix size.
For `SL₂` it is jointly surjective at two coprime moduli by the Chinese remainder theorem.
For `n` of even cardinality, scalar extension `SL(n, R) → SL(n, S)` commutes with negation, and
the base-change map `SL(n, R) → GL(n, S)` commutes with negation, sending `-I` to `-I`. Basic
coordinate descriptions for `SL₂` and its image under `mapGL` are also recorded here for
downstream matrix computations, together with what the determinant says about a matrix with a
prescribed bottom row `(c, d)`: it is the Bézout relation `a d - b c = 1` for the top row
`(a, b)`.

`mem_center_iff_eq_one_or_eq_neg_one` pins down `±I` itself, which is what the base-change
statement moves around:
over a commutative ring without zero divisors the centre of `SL₂` is exactly `{±I}`, the
scalar form Mathlib gives having no other square roots of `1` to offer.

The general positive-size center is identified with the corresponding roots-of-unity group by
specializing Mathlib's finite-index-type equivalence to `Fin n`.

For any finite index type `ι`, the kernel of reduction `SL(ι, ℤ) → SL(ι, ℤ/Nℤ)`, the principal
congruence subgroup of level `N`, is described entrywise: it consists of the matrices congruent
to the identity modulo `N`. The same description holds for reduction `SL(ι, A) → SL(ι, A ⧸ I)`
modulo an ideal of a commutative ring.

Surjectivity follows from `Ideal.specialLinearGroup_map_quotientMk_surjective` and Mathlib’s
`Int.quotientSpanNatEquivZMod`. The original `SL₂` proof was ported from the AINTLIB
`LeanModularForms` project
(`LeanModularForms/HeckeRIngs/GLn/SL2Surjection.lean`, Chris Birkbeck). It realizes every unit of
`ZMod N` as the lower-right entry of a matrix in `Γ₀(N)`, providing the lifts used to define
diamond operators.

The two-modulus form generalizes an ad-hoc instance from the same project at commit
`2baa76f742bdb4fb8ee323fabba41203bd390e08` (Apache-2.0):
`LeanModularForms/StrongMultiplicityOne/DescentCosets.lean` proves `descendExtraGamma_exists`
for the single coprime pair `(p, N / p)`. The statement here is the general coprime pair, and the
proof is independent of the source's.

* `Matrix.SpecialLinearGroup.map_intCast_zmod_surjective`: surjective reduction in every finite
  size.
  `Matrix.SpecialLinearGroup.map_intCast_zmod_prod_surjective` is the two-modulus form for `SL₂`:
  reductions prescribed at coprime `d` and `d'` are realized by one integral matrix.
* `Matrix.SpecialLinearGroup.exists_mul_diagonal_eq_diagonal_mul`: for a unit `u` modulo `d`,
  every `γ ∈ SL₂(ℤ)` has a twist `γ'` with `γ' diag(1, u) = diag(1, u) γ` modulo `d`.
* `Matrix.SpecialLinearGroup.mem_ker_map_iff`, `Matrix.SpecialLinearGroup.ker_map_mono`: an
  element of `SL(ι, R)` lies in the kernel of base change along `f : R →+* S` iff it is congruent
  to the identity modulo `RingHom.ker f` entrywise, and these kernels grow with `RingHom.ker f`.
* `Matrix.SpecialLinearGroup.mem_ker_map_intCast_zmod_iff`: an element of `SL(ι, ℤ)` lies in
  the kernel of reduction modulo `N` iff it is congruent to the identity modulo `N` entrywise.
* `Matrix.SpecialLinearGroup.mem_ker_map_quotientMk_iff`,
  `Matrix.SpecialLinearGroup.ker_map_quotientMk_mono`: the same entrywise description modulo an
  ideal `I`, and monotonicity of these kernels in `I`.
* `Matrix.SpecialLinearGroup.toGL_mem_ker_map_iff`, `Matrix.SpecialLinearGroup.kerMapToGL`:
  `toGL` identifies the kernel of base change on `SL(ι, -)` with its preimage of the kernel of
  base change on `GL ι`, and restricts to a homomorphism between these kernels.
* `Matrix.SpecialLinearGroup.ker_map_quotientMk_bot` and
  `Matrix.SpecialLinearGroup.ker_map_quotientMk_top`: the kernels at the zero and unit ideals are
  trivial and full, respectively.
* `RingEquiv.map_specialLinearGroup_ker_map_quotientMk`: a ring isomorphism carries the kernel
  at `I` to the kernel at `I.map e`. The induced isomorphism on special linear groups over the
  quotient rings is `Matrix.SpecialLinearGroup.mapEquiv` of Mathlib's `Ideal.quotientEquiv`.
* `Matrix.SpecialLinearGroup.map_injective` and `Matrix.SpecialLinearGroup.mem_range_map_iff`:
  along an injective ring hom, base change is injective and its range is described entrywise.
* `Matrix.SpecialLinearGroup.map_neg`, `Matrix.SpecialLinearGroup.map_neg_one`, and
  `Matrix.SpecialLinearGroup.map_zpowers_neg_one`: for `n` of even cardinality,
  `map f (-g) = -map f g`, `map f (-1) = -1`, and
  `(Subgroup.zpowers (-1)).map (map f) = Subgroup.zpowers (-1)`.
* `Matrix.SpecialLinearGroup.mapGL_neg` and `Matrix.SpecialLinearGroup.mapGL_neg_one`:
  `mapGL S (-g) = -mapGL S g`, in particular `mapGL S (-1) = -1`.
* `Matrix.SpecialLinearGroup.toGL_neg_one`, `Matrix.SpecialLinearGroup.neg_one_eq_one_iff` and
  `Matrix.SpecialLinearGroup.neg_one_eq_one_iff_dvd_two`: `-I` of `SL(n, R)` is `-I` of
  `GL(n, R)`, and it equals `I` exactly when `-1 = 1` in `R`; in `SL(2, ℤ/Nℤ)`, when `N ∣ 2`.
* `Matrix.SpecialLinearGroup.toGL_neg`: likewise `toGL (-g) = -toGL g`.
* `Matrix.SpecialLinearGroup.vecMul_eq_iff_eq_vecMul_inv`: right multiplication of row vectors
  by `g` is inverted by `g⁻¹`.
* `Matrix.SpecialLinearGroup.sum_comp_vecMul`: over a finite ring, this right multiplication
  leaves sums over all row vectors unchanged.
* `Matrix.SpecialLinearGroup.vecMul_map_mul` and
  `Matrix.SpecialLinearGroup.vecMul_map_inv_vecMul_map`: through a ring hom of the entries,
  the right action on row vectors composes as a right action, and `g⁻¹` is undone by `g`.
* `Matrix.SpecialLinearGroup.intCast_comp_vecCons_eq_zsmul_vecMul_inv`: the bottom row of
  `γ⁻¹` for `γ = [a, b; c, d] ∈ SL₂(ℤ)` is `(-c, a)`, in any commutative ring; and
  `Matrix.SpecialLinearGroup.neg_vecMul_inv`: replacing `γ` by `-γ` negates `v ᵥ* γ⁻¹`.
* `Matrix.SpecialLinearGroup.vecMul_inv_apply_zero` and
  `Matrix.SpecialLinearGroup.vecMul_inv_apply_one`: the coordinates of `x ᵥ* γ⁻¹` for
  `γ ∈ SL₂(R)` in terms of those of `x` and `γ`.
* `Matrix.SpecialLinearGroup` is countable when its coefficient ring is.
* `Matrix.SpecialLinearGroup.coe_ne_zero`: a square matrix of determinant one over a nontrivial
  ring, indexed by a nonempty type, is nonzero.
* `Matrix.SpecialLinearGroup.coe_mul_coe_inv` and `Matrix.SpecialLinearGroup.coe_inv_mul_coe`:
  an element of `SL(n, R)` and its inverse multiply to `1` as matrices.
* `Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one`: the determinant-one identity in
  coordinates, with `intCast_fin_two_mul_sub_mul_eq_one` its cast from `SL₂(ℤ)` to any
  nonassociative ring.
* `Matrix.SpecialLinearGroup.odd_apply_one_of_even_apply_zero`: in a row of an element of
  `SL₂(ℤ)` with even first entry, the second entry is odd.
* `Matrix.SpecialLinearGroup.coe_GL_eq_mapGL`: the coercion of `SL(n, ℤ)` into `GL(n, S)` is
  `mapGL S`.
* `Matrix.SpecialLinearGroup.coe_mapGL_int`: the matrix of `mapGL S` on `SL(n, ℤ)` is the
  entrywise integer cast.
* `Matrix.SpecialLinearGroup.coe_mapGL_fin_two`: the entrywise matrix of `mapGL S` on `SL₂(R)`,
  with `coe_mapGL_int_rat_fin_two` its `ℤ`-to-`ℚ` specialization.
* `Matrix.SpecialLinearGroup.mul_sub_mul_eq_one_of_lowerRow`: a bottom row `(c, d)` of an
  `SL₂(R)` matrix over a commutative ring gives the Bézout relation `a d - b c = 1` for its top
  row `(a, b)`.
* `Matrix.SpecialLinearGroup.apply_zero_zero_mul_apply_one_one_of_apply_one_zero_eq_zero`: an
  upper triangular `(a b; 0 d)` in `SL₂(R)` has `a d = 1`.
* `Matrix.SpecialLinearGroup.apply_zero_zero_ne_zero_of_apply_one_zero_eq_zero` and
  `Matrix.SpecialLinearGroup.apply_one_one_ne_zero_of_apply_one_zero_eq_zero`: over a nontrivial
  ring, both diagonal entries of such a matrix are nonzero.
* `Matrix.SpecialLinearGroup.centerMulEquivRootsOfUnityFin`: the center of `SL(Fin n, A)` is
  `rootsOfUnity n A` when `0 < n`.
* `Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one` and
  `Matrix.SpecialLinearGroup.center_eq_zpowers_neg_one`: the centre of `SL₂` is `{±I}`, i.e.
  `Subgroup.zpowers (-1)`, when `R` has no zero divisors.
* `Matrix.SpecialLinearGroup.not_exists_isComplement'_center`: over any commutative ring `R` with
  `(2 : R) ≠ 0`, the centre of `SL₂(R)` admits no complement in `SL₂(R)`.
* `Matrix.SpecialLinearGroup.finite_center`: the centre of `SL(n, R)` is finite when `R` has no
  zero divisors.
* `Matrix.SpecialLinearGroup.card_center_le_two`: the centre of `SL₂` has order at most two.
* `Matrix.SpecialLinearGroup.card_center_eq_two` and
  `Matrix.SpecialLinearGroup.card_center_eq_two_of_neZero`: it has order exactly two when
  `-I ≠ I`, equivalently when `(2 : R) ≠ 0`.
* `Matrix.SpecialLinearGroup.center_le_iff_neg_one_mem`: a subgroup of `SL₂` contains the centre
  exactly when it contains `-I`.
* `Matrix.SpecialLinearGroup.center_le_range_map_intCast`: the centre of `SL₂(R)` lies in the
  image of `SL₂(ℤ)`.
* `Matrix.SpecialLinearGroup.index_eq_two_mul_index_withCenter_of_neg_one_notMem` and
  `Matrix.SpecialLinearGroup.relIndex_withCenter_eq_two_of_neg_one_notMem`: when `-I ∉ Γ`,
  `[SL₂(R) : Γ] = 2 · [SL₂(R) : ±Γ]`.
* `Matrix.SpecialLinearGroup.disjoint_center_iff_neg_one_notMem`: the simp-normal form of the
  `= 1` case, `Disjoint (center _) Γ ↔ -I ∉ Γ`.
* `Matrix.SpecialLinearGroup.card_center_subgroupOf_eq_two_iff` and
  `Matrix.SpecialLinearGroup.card_center_subgroupOf_eq_one_iff`: for a subgroup `Γ ≤ SL₂`, the
  part of the centre that `Γ` contains has order `2` exactly when `-I ∈ Γ` and `1` exactly when
  it does not — both under `-1 ≠ 1`, which fails exactly when `(2 : R) = 0`.
* `Matrix.SpecialLinearGroup.card_center_subgroupOf_eq_one_or_two`: that order is `1` or `2`,
  needing no hypothesis beyond `NoZeroDivisors R`.

* Shimura, *Introduction to the arithmetic theory of automorphic functions*, §1.6
* Serre, *A course in arithmetic*, Ch. VII
-/

public section

open Matrix

open scoped MatrixGroups

variable {d : ℕ}

namespace Matrix.SpecialLinearGroup

/-- **`SL(n, R)` is countable when the coefficient ring is**, the index type being finite. -/
instance {R : Type*} [CommRing R] [Countable R] {n : Type*} [Fintype n] [DecidableEq n] :
    Countable (SpecialLinearGroup n R) :=
  letI : Countable (Matrix n n R) := inferInstanceAs (Countable (n → n → R))
  inferInstanceAs (Countable { A : Matrix n n R // A.det = 1 })

/-- Right multiplication of row vectors by `g ∈ SL(n, R)` is inverted by `g⁻¹`. -/
theorem vecMul_eq_iff_eq_vecMul_inv {R : Type*} [CommRing R] {n : Type*} [Fintype n]
    [DecidableEq n] (g : SpecialLinearGroup n R) (a y : n → R) :
    a ᵥ* (g : Matrix n n R) = y ↔ a = y ᵥ* ((g⁻¹ : SpecialLinearGroup n R) : Matrix n n R) := by
  simpa [← map_inv] using GeneralLinearGroup.vecMul_eq_iff_eq_vecMul_inv (toGL g) a y

/-- Right multiplication of row vectors by `g ∈ SL(n, R)` permutes `n → R`, so it does not change
a sum over all row vectors when `R` is finite. -/
theorem sum_comp_vecMul {R : Type*} [CommRing R] [Fintype R] {n : Type*} [Fintype n]
    [DecidableEq n] {M : Type*} [AddCommMonoid M] (F : (n → R) → M)
    (g : SpecialLinearGroup n R) :
    ∑ a, F (a ᵥ* (g : Matrix n n R)) = ∑ a, F a :=
  Fintype.sum_equiv
    { toFun a := a ᵥ* (g : Matrix n n R)
      invFun y := y ᵥ* ((g⁻¹ : SpecialLinearGroup n R) : Matrix n n R)
      left_inv a := ((vecMul_eq_iff_eq_vecMul_inv g a _).mp rfl).symm
      right_inv y := (vecMul_eq_iff_eq_vecMul_inv g _ y).mpr rfl }
    _ _ fun _ ↦ rfl

/-- The first coordinate of `x γ⁻¹` for `γ ∈ SL₂(R)`. -/
lemma vecMul_inv_apply_zero {R : Type*} [CommRing R] (x : Fin 2 → R) (γ : SL(2, R)) :
    (x ᵥ* ((γ⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R)) 0 = x 0 * γ 1 1 - x 1 * γ 1 0 := by
  simp [vecMul, dotProduct, Matrix.adjugate_fin_two]
  ring

/-- The second coordinate of `x γ⁻¹` for `γ ∈ SL₂(R)`. -/
lemma vecMul_inv_apply_one {R : Type*} [CommRing R] (x : Fin 2 → R) (γ : SL(2, R)) :
    (x ᵥ* ((γ⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R)) 1 = -(x 0 * γ 0 1) + x 1 * γ 0 0 := by
  simp [vecMul, dotProduct, Matrix.adjugate_fin_two]

/-- The determinant-one identity for an element of `SL₂(R)`, written in coordinates. -/
lemma fin_two_mul_sub_mul_eq_one {R : Type*} [CommRing R] (g : SL(2, R)) :
    g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  simpa only [Matrix.det_fin_two] using g.det_coe

/-- The determinant-one identity for an element of `SL₂(ℤ)`, cast to any nonassociative ring. -/
lemma intCast_fin_two_mul_sub_mul_eq_one {R : Type*} [NonAssocRing R] (g : SL(2, ℤ)) :
    ((g 0 0 : ℤ) : R) * (g 1 1 : ℤ) - (g 0 1 : ℤ) * (g 1 0 : ℤ) = 1 := by
  exact_mod_cast congrArg (Int.cast : ℤ → R) g.fin_two_mul_sub_mul_eq_one

/-- In a row of an element of `SL₂(ℤ)`, if the first entry is even then the second is odd, the two
being coprime. -/
lemma odd_apply_one_of_even_apply_zero (g : SL(2, ℤ)) {i : Fin 2} (h : Even (g i 0)) :
    Odd (g i 1) := by
  refine (Int.even_or_odd (g i 1)).resolve_left fun he ↦ ?_
  have hu := (g.isCoprime_row i).isUnit_of_dvd' (even_iff_two_dvd.mp h) (even_iff_two_dvd.mp he)
  rcases Int.isUnit_iff.mp hu with h | h <;> omega

/-- The coercion of `SL(n, ℤ)` into `GL(n, S)` is `mapGL S`. -/
lemma coe_GL_eq_mapGL {n : Type*} [Fintype n] [DecidableEq n] {S : Type*} [CommRing S]
    (g : SpecialLinearGroup n ℤ) : (g : GL n S) = mapGL S g :=
  rfl

/-- The matrix of `mapGL S σ` for an integral `σ` is its entrywise integer cast: this is
`mapGL_coe_matrix` with `algebraMap ℤ S` written as `Int.cast`. -/
lemma coe_mapGL_int {n : Type*} [Fintype n] [DecidableEq n] {S : Type*} [CommRing S]
    (σ : SpecialLinearGroup n ℤ) :
    (↑(mapGL S σ) : Matrix n n S) = (σ : Matrix n n ℤ).map (Int.cast : ℤ → S) := by
  simp [mapGL_coe_matrix, algebraMap_int_eq]

/-- The matrix of `mapGL S σ`, written entrywise for `σ ∈ SL₂(R)`. -/
lemma coe_mapGL_fin_two {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (σ : SL(2, R)) :
    (↑(mapGL S σ) : Matrix (Fin 2) (Fin 2) S) =
      !![algebraMap R S (σ 0 0), algebraMap R S (σ 0 1);
        algebraMap R S (σ 1 0), algebraMap R S (σ 1 1)] := by
  rw [mapGL_coe_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The rational matrix of `mapGL ℚ σ`, written entrywise for `σ ∈ SL₂(ℤ)`. -/
lemma coe_mapGL_int_rat_fin_two (σ : SL(2, ℤ)) :
    (↑(mapGL ℚ σ) : Matrix (Fin 2) (Fin 2) ℚ) =
      !![((σ 0 0 : ℤ) : ℚ), ((σ 0 1 : ℤ) : ℚ);
        ((σ 1 0 : ℤ) : ℚ), ((σ 1 1 : ℤ) : ℚ)] := by
  simpa only [eq_intCast] using coe_mapGL_fin_two (S := ℚ) σ

/-- The top row `(a, b)` of an `SL₂(R)` matrix with bottom row `(c, d)` satisfies the Bézout
relation `a d - b c = 1`. -/
lemma mul_sub_mul_eq_one_of_lowerRow {R : Type*} [CommRing R] {c d : R} {σ : SL(2, R)}
    (hσ10 : σ 1 0 = c) (hσ11 : σ 1 1 = d) : σ 0 0 * d - σ 0 1 * c = 1 := by
  simpa only [hσ10, hσ11] using fin_two_mul_sub_mul_eq_one σ

/-- For `n` of even cardinality, scalar extension `SL(n, R) →* SL(n, S)` commutes with negation. -/
@[simp]
protected lemma map_neg {n R S : Type*} [Fintype n] [DecidableEq n] [CommRing R] [CommRing S]
    [Fact (Even (Fintype.card n))] (f : R →+* S) (g : SpecialLinearGroup n R) :
    map f (-g) = -map f g :=
  Subtype.ext <| f.mapMatrix.map_neg (g : Matrix n n R)

/-- The base-change map `SL(n, R) → GL(n, S)` commutes with negation. -/
@[simp]
lemma mapGL_neg {n R S : Type*} [Fintype n] [DecidableEq n] [CommRing R] [CommRing S]
    [Algebra R S] [Fact (Even (Fintype.card n))] (g : SpecialLinearGroup n R) :
    mapGL S (-g) = -mapGL S g := by
  ext i j
  simp [mapGL]

/-- `-I` maps to `-I` under `SL(n, R) → GL(n, S)`. -/
lemma mapGL_neg_one {n R S : Type*} [Fintype n] [DecidableEq n] [CommRing R] [CommRing S]
    [Algebra R S] [Fact (Even (Fintype.card n))] :
    mapGL S (-1 : SpecialLinearGroup n R) = -1 := by
  rw [mapGL_neg, map_one]

-- Not `@[simp]`: `simp` proves it from `toGL_neg` and `map_one` (`simpNF`).

variable {R : Type*} [CommRing R]

/-- **The centre of `SL₂` is `{±I}`** over any commutative ring without zero divisors.

`Matrix.SpecialLinearGroup.mem_center_iff` puts a central element in scalar form `r • I` with
`r ^ 2 = 1`; without zero divisors the only such scalars are `±1`, which turns that existential
into an alternative. The hypothesis is needed, not incidental — over `ZMod 8` the scalar `3`
also squares to `1`, so the centre is strictly larger than `{±I}` there.

`@[simp]` because the rewrite terminates: it takes a structured membership to a disjunction of
equalities, and nothing rewrites `γ ∈ Subgroup.center _` first — Mathlib's general
`Subgroup.mem_center_iff` is `@[to_additive]` but carries no `simp` attribute. -/
@[simp]
theorem mem_center_iff_eq_one_or_eq_neg_one [NoZeroDivisors R] {γ : SpecialLinearGroup (Fin 2) R} :
    γ ∈ Subgroup.center (SpecialLinearGroup (Fin 2) R) ↔ γ = 1 ∨ γ = -1 := by
  refine ⟨fun hγ ↦ ?_, ?_⟩
  · obtain ⟨r, hr, hscal⟩ := mem_center_iff.mp hγ
    -- `r ^ 2 = 1` has only the two roots because `R` has no zero divisors.
    rcases mul_self_eq_one_iff.mp (by simpa [pow_two] using hr) with rfl | rfl <;> [left; right] <;>
      exact Subtype.ext (by simpa [map_neg, map_one] using hscal.symm)
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_center_iff.mpr fun g ↦ by rw [neg_one_mul, mul_neg_one]

-- the count is between one and two, and the name says both halves: the identity is always
-- there, and the inclusion of `Γ ⊓ {±I}` into `{±I}` caps it by `card_center_le_two`

/-- The `(1,0)` coordinate of the inverse of an `SL₂` element, from `SL2_inv_expl`. -/
@[simp]
lemma inv_apply_one_zero (M : SpecialLinearGroup (Fin 2) R) :
    (M⁻¹ : SpecialLinearGroup (Fin 2) R) 1 0 = -(M 1 0) := by
  rw [SL2_inv_expl]
  rfl

/-- The `(1,1)` coordinate of the inverse of an `SL₂` element, from `SL2_inv_expl`. -/
@[simp]
lemma inv_apply_one_one (M : SpecialLinearGroup (Fin 2) R) :
    (M⁻¹ : SpecialLinearGroup (Fin 2) R) 1 1 = M 0 0 := by
  rw [SL2_inv_expl]
  rfl

/-- Reduction of integral determinant-one matrices modulo `d` is surjective in every finite
matrix size. For `SL₂` this is strong approximation (Shimura §1.6; Serre Ch. VII). -/
theorem map_intCast_zmod_surjective {n : Type*} [Fintype n] [DecidableEq n] :
    Function.Surjective (SpecialLinearGroup.map (n := n) (Int.castRingHom (ZMod d))) := by
  rw [← Int.quotientSpanNatEquivZMod_comp_Quotient_mk d, ← map_comp_map,
    ← toMonoidHom_mapEquiv]
  exact (mapEquiv n (Int.quotientSpanNatEquivZMod d)).surjective.comp
    (Ideal.span {(d : ℤ)}).specialLinearGroup_map_quotientMk_surjective

/-- **Entrywise kernel test**: `γ ∈ SL(ι, R)` lies in the kernel of base change along a ring
hom `f : R →+* S` iff it is congruent to the identity modulo `RingHom.ker f` entrywise. -/
theorem mem_ker_map_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {R S : Type*} [CommRing R]
    [CommRing S] {f : R →+* S} {γ : SpecialLinearGroup ι R} :
    γ ∈ (map f).ker ↔ ∀ i j, (γ : Matrix ι ι R) i j - (1 : Matrix ι ι R) i j ∈ RingHom.ker f := by
  rw [MonoidHom.mem_ker, SpecialLinearGroup.ext_iff]
  simp only [map_apply_coe, RingHom.mapMatrix_apply, coe_one, ← Matrix.map_one f (map_zero _) (map_one _),
    Matrix.map_apply, RingHom.mem_ker, map_sub, sub_eq_zero]

/-- **Entrywise kernel test**: `γ ∈ SL(ι, ℤ)` lies in the principal congruence subgroup of level
`N`, the kernel of reduction modulo `N`, iff it is congruent to the identity modulo `N`
entrywise. -/
theorem mem_ker_map_intCast_zmod_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}
    {γ : SpecialLinearGroup ι ℤ} :
    γ ∈ (map (Int.castRingHom (ZMod N))).ker ↔
      ∀ i j, (N : ℤ) ∣ (γ : Matrix ι ι ℤ) i j - if i = j then 1 else 0 := by
  simp only [mem_ker_map_iff, RingHom.mem_ker, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd,
    Matrix.one_apply]

section Congruence

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

end Congruence

end Matrix.SpecialLinearGroup
