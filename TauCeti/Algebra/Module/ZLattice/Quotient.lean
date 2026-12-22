/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.GroupTheory.IndexNSmul
public import Mathlib.LinearAlgebra.FreeModule.ModN
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Group.TransferInstance
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.Algebra.Module.ZLattice.Basic
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup
public import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.Topology.Algebra.Module.Quotient
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Topology.Algebra.Module.Equiv
import TauCeti.LinearAlgebra.FreeModule.ModN
public import Backport.Patch.Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.CategoryTheory.Linear.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Backport.Patch.Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Backport.Patch.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Backport.Patch.Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Backport.Patch.Mathlib.RingTheory.FractionalIdeal.Basic
public import Backport.Patch.Mathlib.RingTheory.Int.Basic
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Backport.Patch.Mathlib.RingTheory.Localization.NumDen
public import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
Let `L : Submodule ℤ E` be a full lattice, `IsZLattice ℝ L`, in a finite-dimensional real normed
space `E`. The orbit space `AddAction.orbitRel.Quotient L E` of translation by `L`, with the
additive group structure of `E ⧸ L` (`Submodule.orbitRelQuotientAddEquiv`), is the image of a
compact fundamental parallelepiped of the lattice, so it is compact. For a complex vector space
`E` this is the compactness of the complex torus `E / L`.

A lattice basis also supplies circle coordinates on the quotient: reduce its real coordinates
modulo one. The resulting `Module.Basis.quotientLatticeEquiv` is an isomorphism of topological
additive groups onto a product of additive circles.

If `L ∩ V` is a full lattice in a subspace `V`, the map `V / (L ∩ V) → E / L` induced by the
inclusion is a closed embedding, so the compact torus `V / (L ∩ V)` is identified with a closed
subgroup of `E / L`.

For a linear map `f : E → E'` carrying `L` into a subgroup `L'` of `E'`, the inclusion of `ker f`
induces a map from `ker f / (L ∩ ker f)` into the kernel `f⁻¹(L') / L` of the induced map
`E / L → E' / L'`.

For `c : ℕ`, the lattice `cL` is `(c : ℝ) • L`, read in `L` through `Submodule.submoduleOf`. The
quotient `L / cL` has `c ^ n` elements when `L` has rank `n`, so it is finite for `c ≠ 0`, and
for `c ≠ 0` a `ℤ`-basis of `L` identifies it with `(ℤ / c)^n` by reducing coordinates modulo `c`.

* `Submodule.instCompactSpaceOrbitRelQuotient`: the translation orbit space is compact.
* `QuotientAddGroup.instCompactSpaceOfIsZLattice`,
  `Submodule.instCompactSpaceQuotientToAddSubgroup`: the additive quotient is compact.
* `Module.Basis.latticeCircleCoordinates`: the continuous homomorphism of circle coordinates.
* `Module.Basis.quotientLatticeEquiv`: the quotient is a product of additive circles.
* `Module.Basis.orbitRelQuotientLatticeEquiv`: the same circle coordinates on the orbit space.
* `Submodule.isClosedEmbedding_orbitRelQuotientMap_subtype`: if `L ∩ V` is a full lattice in `V`,
  then `V / (L ∩ V) → E / L` is a closed embedding.
* `Submodule.orbitRelQuotientToKerOrbitRelQuotientMap`: for a linear map `f` carrying `L` into
  `L'`, the map `ker f / (L ∩ ker f) → f⁻¹(L') / L` into the kernel of the induced map
  `E / L → E' / L'`, induced by the inclusion of `ker f`.
* `ZLattice.card_quotient_smul_submoduleOf`: `L / cL` has `c ^ n` elements for a full lattice
  `L` of rank `n`; it is finite for `c ≠ 0`.
* `Module.Basis.quotientSmulEquivPiZMod`: for `c ≠ 0`, the coordinates modulo `c` in a `ℤ`-basis
  of `L` identify `L / cL` with `(ℤ / c)^n`.

* Christina Birkenhake and Herbert Lange, *Complex Abelian Varieties*, second edition,
  Grundlehren der mathematischen Wissenschaften 302, Springer, 2004, Chapter 1, Section 1.1.
-/

public section

noncomputable section

namespace Module.Basis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {L : AddSubgroup E} [DiscreteTopology L] [IsZLattice ℝ L.toIntSubmodule]
  {ι : Type*} [Fintype ι] (b : Basis ι ℤ L.toIntSubmodule)

end Module.Basis

namespace Module.Basis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L] {ι : Type*} [Fintype ι]
  (b : Basis ι ℤ L)

end Module.Basis

/-! ### Subtori -/

section Subtorus

open Topology

variable {K : Type*} [NormedField K] [NormedSpace ℝ K]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace K E] [IsScalarTower ℝ K E]
  [FiniteDimensional ℝ E] (L : Submodule ℤ E)

end Subtorus

/-! ### The kernel inclusion -/

section KernelInclusion

variable {𝕜 : Type*} [NormedField 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {E' : Type*} [AddCommGroup E'] [Module 𝕜 E'] (L : Submodule ℤ E) {L' : Submodule ℤ E'}
  (f : E →ₗ[𝕜] E') (h : L ≤ L'.comap (f.restrictScalars ℤ))

end KernelInclusion

/-! ### The quotient `L / cL` -/

open Module Submodule
open scoped Pointwise

namespace ZLattice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : Submodule ℤ E}

/-- A vector of `L` lies in `cL = (c : ℝ) • L` exactly when it is `c` times a vector of `L`. -/
theorem mem_smul_submoduleOf_iff {c : ℕ} {v : L} :
    v ∈ ((c : ℝ) • L).submoduleOf L ↔ ∃ w : L, c • w = v := by
  rw [submoduleOf, Submodule.mem_comap, subtype_apply, mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨w, hw, h⟩
    exact ⟨⟨w, hw⟩, Subtype.ext (by rw [← h, Submodule.coe_smul_of_tower, Nat.cast_smul_eq_nsmul])⟩
  · rintro ⟨w, rfl⟩
    exact ⟨w, w.property, by rw [Submodule.coe_smul_of_tower, Nat.cast_smul_eq_nsmul]⟩

variable (L) in
/-- For `c : ℕ`, the lattice `cL = (c : ℝ) • L` is contained in `L`. -/
theorem natCast_smul_le (c : ℕ) : (c : ℝ) • L ≤ L := by
  rintro _ ⟨w, hw, rfl⟩
  simpa [Nat.cast_smul_eq_nsmul] using L.nsmul_mem hw c

/-- The lattice `cL` is the image of multiplication by `c` on `L`, the submodule that Mathlib's
`ModN L c` quotients by. -/
theorem smul_submoduleOf_eq_range_lsmul (c : ℕ) :
    ((c : ℝ) • L).submoduleOf L = LinearMap.range (LinearMap.lsmul ℤ L c) := by
  ext v
  simp [mem_smul_submoduleOf_iff]

/-- For a `ℤ`-basis `b` of `L` and `c ≠ 0`, reduction modulo `c` of the coordinates in `b`
identifies `L / cL` with `(ℤ / c)^ι`. This is the coordinate map of the basis `ModN.basis b` of
`L / cL` over `ℤ / c`. -/
noncomputable def _root_.Module.Basis.quotientSmulEquivPiZMod {ι : Type*} [Finite ι]
    (b : Basis ι ℤ L) (c : ℕ) [NeZero c] : (L ⧸ ((c : ℝ) • L).submoduleOf L) ≃ₗ[ℤ] (ι → ZMod c) :=
  (Submodule.quotEquivOfEq _ _ (smul_submoduleOf_eq_range_lsmul c)).trans
    ((ModN.basis b).equivFun.restrictScalars ℤ)

/-- The class of `v ∈ L` has the coordinates of `v` in `b`, reduced modulo `c`. -/
@[simp]
theorem _root_.Module.Basis.quotientSmulEquivPiZMod_mk {ι : Type*} [Finite ι] (b : Basis ι ℤ L)
    (c : ℕ) [NeZero c] (v : L) (i : ι) :
    b.quotientSmulEquivPiZMod c (Submodule.Quotient.mk v) i = (b.repr v i : ZMod c) := by
  rw [Module.Basis.quotientSmulEquivPiZMod, LinearEquiv.trans_apply, quotEquivOfEq_mk,
    LinearEquiv.restrictScalars_apply, Basis.equivFun_apply, ModN.basis_repr_mk]

variable (L) [FiniteDimensional ℝ E] [DiscreteTopology L] [IsZLattice ℝ L]

/-- The quotient `L / cL` of a full lattice of rank `n` has `c ^ n` elements. For `c = 0` this
reads `Nat.card L = 0 ^ n`: the lattice is infinite unless `n = 0`. -/
theorem card_quotient_smul_submoduleOf (c : ℕ) :
    Nat.card (L ⧸ ((c : ℝ) • L).submoduleOf L) = c ^ finrank ℝ E := by
  have h : (((c : ℝ) • L).submoduleOf L).toAddSubgroup = (nsmulAddMonoidHom (α := L) c).range := by
    ext v
    simp [mem_smul_submoduleOf_iff]
  rw [← ZLattice.rank ℝ L, ← AddSubgroup.index_range_nsmul L c, ← h]
  -- The quotient by a submodule is by definition the quotient by its additive subgroup, whose
  -- order is the index.
  rfl

instance (c : ℕ) [NeZero c] : Finite (L ⧸ ((c : ℝ) • L).submoduleOf L) :=
  Nat.finite_of_card_ne_zero <| by
    rw [card_quotient_smul_submoduleOf]
    exact pow_ne_zero _ (NeZero.ne c)

/-- The finite quotient `L / cL` as a `Fintype`, so that finite sums over it, such as the Gauss
sums of a lattice, elaborate for a full lattice and `c ≠ 0`. -/
noncomputable instance instFintypeQuotientSmulSubmoduleOf (c : ℕ) [NeZero c] :
    Fintype (L ⧸ ((c : ℝ) • L).submoduleOf L) :=
  Fintype.ofFinite _

end ZLattice
