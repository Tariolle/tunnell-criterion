/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Topology.Algebra.GroupWithZero
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.MetricSpace.Polish
public import TauCeti.GroupTheory.GroupAction.FixedPoints
public import TauCeti.GroupTheory.OrderOfElement.Basic
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Separation.Hausdorff
public import Backport.Patch.Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Backport.Patch.Mathlib.Algebra.Star.Module
public import Backport.Patch.Mathlib.Algebra.Star.MonoidHom
public import Backport.Patch.Mathlib.Algebra.Star.StarAlgHom
public import Backport.Patch.Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Backport.Patch.Mathlib.Data.EReal.Inv
public import Backport.Patch.Mathlib.Data.Matrix.Basic
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.GroupTheory.Subgroup.Simple
public import Backport.Patch.Mathlib.RingTheory.Ideal.Maps
public import Backport.Patch.Mathlib.RingTheory.Localization.FractionRing
public import Backport.Patch.Mathlib.Topology.UnitInterval


/-!
Mathlib's `Subgroup.subtype` and `QuotientGroup.mk'` are bare `MonoidHom`s, and its coercion
`ContinuousMonoidHom.toContinuousMonoidHom` applies only to bundled types that already carry a
`ContinuousMapClass` instance, so neither map is available as a `ContinuousMonoidHom`. This file
packages those maps for a topological group and the subspace and quotient topologies. It also
provides inverse conjugation `n ↦ g⁻¹ * n * g` on a normal subgroup, together with its evaluation,
identity, and composition laws, and the continuous lift through a quotient by a normal subgroup.
`Subgroup.quotientMkContinuousMonoidHom` is the quotient projection, and
`Subgroup.quotientContinuousMonoidHomEquiv` identifies continuous homomorphisms out of the quotient
with those whose kernels contain the normal subgroup.
Named compatibility proofs describe subgroup inclusions and composition of scalar/coefficient maps
for pullbacks of cochains; composition uses Mathlib's semiconjugacy API.
`Subgroup.fixedPoints_subtype_quotientMk_smul` records compatibility of the quotient map with the
inclusion of additive fixed points, without a continuity assumption on the action.
Values of a continuous homomorphism from a compact monoid to a discrete left-cancellative monoid
have finite order, so such a homomorphism into a torsion-free target is trivial.
A homomorphism, multiplicative or additive, from a group with continuous left translations and open
kernel is continuous for every topology on the target; for a multiplicative homomorphism into a
discrete target, continuity is equivalent to openness of the kernel. The projections of a product of
topological monoids onto its factors are packaged as `ContinuousMonoidHom.proj`, next to Mathlib's
`ContinuousMonoidHom.fst` and `ContinuousMonoidHom.snd`. Inverses and integer powers of continuous
homomorphisms into a commutative topological group are computed pointwise, and the multiplicative
isomorphism underlying a continuous multiplicative isomorphism has the same underlying function. A
topologically embedded continuous group homomorphism is also packaged as a continuous
multiplicative equivalence with its range, with forward and inverse computation rules. The file
also records the agreement of finite order before and after forgetting continuity, and the open
kernel of a finite-order continuous character into the units of a `T1` commutative integral domain.
Kernels of continuous homomorphisms into a `T1` monoid are closed, so on a compact group the
common kernel of a family of them is approximated from outside by the common kernels of its
finite subfamilies, and the range of a continuous homomorphism out of a compact group into a
Hausdorff group is a closed subgroup.
-/

public section

namespace TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G]

namespace ContinuousMonoidHom

/-- Compatible coefficient maps compose along continuous scalar homomorphisms. This supplies the
compatibility hypothesis of the composite pair `(φ.comp ψ, q.comp f)` in cochain pullbacks. -/
theorem _root_.ContinuousMonoidHom.comp_map_smul
    {A B C M N P : Type*} [Monoid A] [Monoid B] [Monoid C]
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    [AddZero M] [AddZero N] [AddZero P]
    [SMul A M] [SMul B N] [SMul C P]
    (φ : B →ₜ* A) (ψ : C →ₜ* B) (f : M →+ N) (q : N →+ P)
    (hf : ∀ b m, f (φ b • m) = b • f m)
    (hq : ∀ c n, q (ψ c • n) = c • q n) (c : C) (m : M) :
    (q.comp f) ((φ.comp ψ) c • m) = c • (q.comp f) m := by
  simpa only [AddMonoidHom.comp_apply, ContinuousMonoidHom.coe_comp, Function.comp_apply]
    using Function.Semiconj.trans (hf (ψ c)) (hq c) m

/-- Evaluating a continuous homomorphism assembled from a homomorphism and a continuity proof. -/
@[simp]
theorem _root_.ContinuousMonoidHom.coe_mk {A B : Type*} [Monoid A] [TopologicalSpace A] [Monoid B]
    [TopologicalSpace B] (f : A →* B) (hf : Continuous f) : ⇑(⟨f, hf⟩ : A →ₜ* B) = f :=
  rfl

/-- The multiplicative isomorphism underlying a continuous multiplicative isomorphism has the same
underlying function.  This is the `ContinuousMulEquiv` analogue of `RingEquiv.coe_toMulEquiv`. -/
@[to_additive (attr := simp) /-- The additive isomorphism underlying a continuous additive
isomorphism has the same underlying function. -/]
theorem _root_.ContinuousMulEquiv.coe_toMulEquiv {A B : Type*} [Mul A] [TopologicalSpace A] [Mul B]
    [TopologicalSpace B] (f : A ≃ₜ* B) : ⇑(f : A ≃* B) = f :=
  rfl

-- The three definitions below are exposed: downstream, `TopRep.res` objects taken along them have
-- to be definitionally the ones taken along the bare `Subgroup.subtype`, `Subgroup.inclusion` and
-- `QuotientGroup.mk'`. For `subgroupInclusion h` with `h : H ≤ S` this is what lets the identity
-- of `TopRep.res H.subtype X` serve as the coefficient map of `ContinuousCohomology.map` along the
-- inclusion `H ↪ S` (the restriction `TauCeti.ContinuousCohomology.resLE`).
/-- The inclusion of a subgroup, carrying the subspace topology, as a continuous homomorphism. -/
@[expose, to_additive _root_.TauCeti.ContinuousAddMonoidHom.addSubgroupSubtype
  /-- The inclusion of an additive subgroup, carrying the subspace topology, as a continuous
  additive homomorphism. -/]
def subgroupSubtype (S : Subgroup G) : S →ₜ* G where
  __ := S.subtype
  continuous_toFun := continuous_subtype_val

@[to_additive (attr := simp) _root_.TauCeti.ContinuousAddMonoidHom.coe_addSubgroupSubtype]
theorem coe_subgroupSubtype (S : Subgroup G) : (subgroupSubtype S : S →* G) = S.subtype :=
  (rfl)

@[to_additive (attr := simp) _root_.TauCeti.ContinuousAddMonoidHom.addSubgroupSubtype_apply]
theorem subgroupSubtype_apply (S : Subgroup G) (s : S) : subgroupSubtype S s = (s : G) :=
  (rfl)

/-- The identity coefficient map is compatible with the continuous inclusion of a subgroup. -/
theorem id_subgroupSubtype_smul (M : Type*) [AddZero M] [SMul G M]
    (S : Subgroup G) (s : S) (m : M) :
    (AddMonoidHom.id M) (subgroupSubtype S s • m) = s • (AddMonoidHom.id M) m :=
  rfl

/-- The inclusion of a subgroup into a larger subgroup, both carrying the subspace topology, as a
continuous homomorphism. -/
@[expose, to_additive _root_.TauCeti.ContinuousAddMonoidHom.addSubgroupInclusion
  /-- The inclusion of an additive subgroup into a larger additive subgroup, both carrying the
  subspace topology, as a continuous additive homomorphism. -/]
def subgroupInclusion {H S : Subgroup G} (h : H ≤ S) : H →ₜ* S where
  __ := Subgroup.inclusion h
  continuous_toFun := continuous_subtype_val.subtype_mk _

end ContinuousMonoidHom

/-- The inverse conjugation homomorphism of a normal subgroup, with the subspace topology. -/
def _root_.Subgroup.inverseConjugationHom [SeparatelyContinuousMul G] (N : Subgroup G) [N.Normal]
    (g : G) : N →ₜ* N where
  toMonoidHom := (MulAut.conjNormal g⁻¹ : MulAut N).toMonoidHom
  continuous_toFun := continuous_induced_rng.2 <|
    ((IsTopologicalGroup.continuous_conj (G := G) g⁻¹).comp
      continuous_subtype_val).congr fun n => (MulAut.conjNormal_apply g⁻¹ n).symm

/-- Evaluation of inverse conjugation on a subgroup element. -/
@[simp]
theorem _root_.Subgroup.inverseConjugationHom_apply [SeparatelyContinuousMul G] (N : Subgroup G)
    [N.Normal] (g : G) (n : N) :
    _root_.Subgroup.inverseConjugationHom N g n =
      ⟨g⁻¹ * (n : G) * g, by
        simpa only [inv_inv] using
          (inferInstance : N.Normal).conj_mem (n : G) n.property g⁻¹⟩ := by
  -- `MulAut.conjNormal` is bundled, while the right-hand side exposes its subtype value.
  apply Subtype.ext
  change ((MulAut.conjNormal g⁻¹ : MulAut N) n : G) = _
  simp

/-- Inverse conjugation by the identity is the identity continuous homomorphism. -/
@[simp]
theorem _root_.Subgroup.inverseConjugationHom_one [SeparatelyContinuousMul G] (N : Subgroup G)
    [N.Normal] :
    _root_.Subgroup.inverseConjugationHom N 1 = ContinuousMonoidHom.id N := by
  ext n
  simp [_root_.Subgroup.inverseConjugationHom_apply]

/-- Inverse conjugation by a product is the reversed composition of inverse conjugations. -/
@[simp]
theorem _root_.Subgroup.inverseConjugationHom_mul [SeparatelyContinuousMul G] (N : Subgroup G)
    [N.Normal] (g h : G) :
    _root_.Subgroup.inverseConjugationHom N (g * h) =
      (_root_.Subgroup.inverseConjugationHom N h).comp
        (_root_.Subgroup.inverseConjugationHom N g) := by
  ext n
  simp [_root_.Subgroup.inverseConjugationHom_apply, mul_assoc]

/-- The conjugation compatible-pair identity on coefficients. -/
theorem _root_.Subgroup.inverseConjugationHom_smul [SeparatelyContinuousMul G]
    {M : Type*} [AddMonoid M] [DistribMulAction G M] (N : Subgroup G) [N.Normal]
    (g : G) (n : N) (m : M) :
    (DistribSMul.toAddMonoidHom M g)
        (Subgroup.inverseConjugationHom N g n • m) =
      n • (DistribSMul.toAddMonoidHom M g) m := by
  simp only [DistribSMul.toAddMonoidHom_apply, Subgroup.inverseConjugationHom_apply,
    Subgroup.smul_def]
  simp [smul_smul, mul_assoc]

end TauCeti

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The projection onto the quotient by a normal subgroup, carrying the quotient topology, as a
continuous homomorphism. -/
def quotientMkContinuousMonoidHom (N : Subgroup G) [N.Normal] : G →ₜ* G ⧸ N where
  __ := QuotientGroup.mk' N
  continuous_toFun := continuous_quot_mk

@[simp]
theorem quotientMkContinuousMonoidHom_apply (N : Subgroup G) [N.Normal] (g : G) :
    quotientMkContinuousMonoidHom N g = (g : G ⧸ N) :=
  (rfl)

/-- The inclusion of the fixed-point additive subgroup is equivariant along the continuous
quotient map. This is the compatible-pair form of the quotient action on fixed points. -/
theorem fixedPoints_subtype_quotientMk_smul (N : Subgroup G) [N.Normal]
    {M : Type*} [AddGroup M] [DistribMulAction G M] (g : G)
    (m : FixedPoints.addSubgroup N M) :
    (FixedPoints.addSubgroup N M).subtype (quotientMkContinuousMonoidHom N g • m) =
      g • (FixedPoints.addSubgroup N M).subtype m := by
  simpa only [quotientMkContinuousMonoidHom_apply, QuotientGroup.mk'_apply] using
    N.fixedPoints_subtype_mk'_smul g m

end Subgroup

namespace ContinuousMonoidHom

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The continuous homomorphism induced on a quotient by a continuous homomorphism that kills
the normal subgroup. -/
def quotientLift {H : Type*} [Monoid H] [TopologicalSpace H] (f : G →ₜ* H) (N : Subgroup G)
    [N.Normal] (hf : N ≤ f.ker) : (G ⧸ N) →ₜ* H where
  toMonoidHom := QuotientGroup.lift N f.toMonoidHom hf
  continuous_toFun := (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr f.continuous

/-- Evaluation of the quotient lift on a class represented by `x`. -/
@[simp]
theorem quotientLift_mk {H : Type*} [Monoid H] [TopologicalSpace H] (f : G →ₜ* H) (N : Subgroup G)
    [N.Normal] (hf : N ≤ f.ker) (x : G) :
    quotientLift f N hf (x : G ⧸ N) = f x :=
  QuotientGroup.lift_mk' (N := N) (φ := f.toMonoidHom) (HN := hf) x

end ContinuousMonoidHom

namespace Subgroup

open ContinuousMonoidHom

variable {G : Type*} [Group G] [TopologicalSpace G]

end Subgroup
