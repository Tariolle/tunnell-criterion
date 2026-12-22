/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- Non-public: flat base change of kernels (`LinearMap.tensorKerEquiv`) and, through this import,
-- of finite products (`TensorProduct.piRight`) are used only to construct the invariant and
-- intertwiner comparisons.
-- Non-public: the finite-product tensor criterion is used only in the fixed-vector proof.
-- Non-public: bijectivity of the base-changed quotient map (`QuotSMulTop.baseChange_mkQ_bijective`)
-- is used only to construct `Representation.baseChangeQuotSMulTopEquiv`.
-- Non-public: the `FGModuleCat`-level projection lemmas `FGModuleCat.hom_hom_ofHom` and
-- `FGModuleCat.hom_hom_add` are used only inside the proofs of the `FDRep` base-change API.
-- Non-public: the bundling lemmas `FDRep.character_of` and `FDRep.character_ρ`, the projection
-- lemmas `FDRep.hom_hom_hom_comm`, `FDRep.tensorUnit_ρ` and `FDRep.tensor_ρ`, and the isomorphism
-- constructor `LinearEquiv.toFDRepIso` are used only inside proofs and definition bodies.

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Backport.Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom
public import Mathlib.Algebra.Group.ConjFinite
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RepresentationTheory.Character
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Data.List.Rotate
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.CategoryTheory.Preadditive.Opposite
public import Mathlib.RingTheory.Finiteness.Small
public import Mathlib.RepresentationTheory.Rep.Res
public import TauCeti.RepresentationTheory.Subrepresentation
public import TauCeti.RepresentationTheory.Invariants
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.Data.Finsupp.SMul
public import TauCeti.RepresentationTheory.QuotSMulTop
public import TauCeti.RepresentationTheory.RestrictScalars
import Mathlib.RingTheory.Flat.Equalizer
import TauCeti.GroupTheory.GroupAction.Closure
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.QuotSMulTop
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Algebra.Algebra.Operations
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.Algebra.Category.FGModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.CategoryTheory.ObjectProperty.EpiMono
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Backport.Patch.Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
public import Backport.Patch.Mathlib.RepresentationTheory.Invariants


/-!
This file extends a representation's scalars to a possibly noncommutative algebra by base-changing
each linear endomorphism. A nonzero common fixed vector after scalar extension to an algebra free
over the base semiring descends to a nonzero common fixed vector over that semiring. Freeness is
inferred automatically for ring algebras over a field. For a semiring algebra `A` over a field `K`,
first install `let : AddCommGroup A := Module.addCommMonoidToAddCommGroup K`.

Two invariants survive the extension unchanged. The **character** is the trace of a linear map, and
the trace of a base-changed endomorphism is the image of the trace
(`LinearMap.trace_baseChange`), so the character of `L ⊗[K] V` is the character of `V` read in `L`.
The **intertwiner space** between two representations of a finite monoid commutes with flat scalar
extension of commutative rings when the source is finite free. An intertwiner is a linear map killed
by the finite family of conditions `σ g ∘ₗ f = f ∘ₗ ρ g`, so its space is a kernel, and flat
extension commutes with that kernel (`LinearMap.tensorKerEquiv`). The version for any monoid and a
free coefficient algebra, and the resulting invariance of intertwiner dimensions over a field, are
in `TauCeti.RepresentationTheory.BaseChange.Intertwiner`.

For a group finitely generated as a monoid, the invariant submodule commutes with flat scalar
extension of commutative rings. Invariants are the kernel of the finite family of maps
`ρ(g) - 1` indexed by a generating set. Flatness preserves that kernel, and the finite product
comparison identifies the base-changed family with the invariance conditions after scalar extension.
For an arbitrary group the natural comparison map `A ⊗_R V^G → (A ⊗_R V)^G` is still injective
when `A` is flat over `R`, since it is the scalar extension of the inclusion `V^G → V`.

**Permutation representations are preserved outright.** A `G`-set `X` gives the free module
`R[X]` with `G` permuting its basis, and extending the scalars along `R → A` gives `A[X]` with the
same permutation: both sides are free on the basis `X`, and the identification matches the basis
vectors, which the two actions permute in the same way. The permutation module also occurs in the
unbundled form `X →₀ R` with the `DistribMulAction` that pushes the support forward
(`Finsupp.comapDistribMulAction`); that form is the same representation read on coefficients
(`TauCeti.ofDistribMulActionComapEquiv`, in `TauCeti.RepresentationTheory.PermutationModule`), so
its scalar extension is a permutation representation too. Over `R = ℤ` this says that the reduction
of a permutation lattice `ℤ[X]` modulo a prime is `k[X]` and its rationalization is `ℚ[X]`.

Scalar extension is also an additive functor on finitely generated representations over commutative
rings, with comparison isomorphisms for tensor units and tensor products. These constructions apply
to torsion modules and do not require the coefficient algebra to be flat.

* `Representation.baseChange`: scalar extension of a representation.
* `Representation.ker_baseChange`: scalar extension to a faithful algebra keeps the kernel of a
  representation on a flat module.
* `Representation.asAlgebraHom_baseChange_mapAlgHom`: an element of `R[G]`, with its coefficients
  mapped to `A`, acts on `A ⊗_R V` as the base change of its action on `V`.
* `Representation.invariantsBaseChangeEquiv`: flat scalar extension of commutative rings
  commutes with taking the invariants of a group finitely generated as a monoid.
* `Representation.invariantsBaseChangeMap`: the comparison map `A ⊗_R V^G → (A ⊗_R V)^G`
  for commutative rings, injective for flat `A`
  (`Representation.invariantsBaseChangeMap_injective`).
* `Representation.averageMap_baseChange`: the averaging projection commutes with scalar
  extension.
* `Representation.equivFinsuppOfBasisLeft_apply_fixed_of_baseChange`: the coordinates of a fixed
  vector of a free scalar extension are fixed.
* `Representation.exists_common_fixed_vector_of_baseChange`: descent of a nonzero common
  fixed vector.
* `Representation.character_baseChange`: the character of a base-changed representation is the
  image of the character.
* `FDRep.character_baseChange`: the same for the scalar extension of an object of `FDRep`.
* `TauCeti.ClassFunction.ofFDRep_baseChange`: the same as class functions, the coefficients changed
  along `algebraMap K L`.
* `Representation.intertwiningDefectAt_baseChange` and
  `Representation.intertwiningDefectAt_homBaseChangeEquiv`: the intertwining defect
  `Representation.intertwiningDefectAt` commutes with scalar extension.
* `Representation.intertwiningMapBaseChangeEquiv`: flat scalar extension of commutative rings
  commutes with intertwiner spaces for finite monoids and finite free source modules.
* `Representation.IntertwiningMap.baseChange`: base change transports an intertwining map.
* `Representation.IntertwiningMap.coe_equivLinearMapAsModule_baseChange`: the module map of a
  base-changed intertwining map `f` is `A ⊗ f`.
* `Representation.Equiv.baseChange`: base change transports an equivalence of representations.
* `LinearMap.isIntertwiningMap_liftBaseChange_iff`: the `A`-linear extension of an `R`-linear map
  intertwines the base-changed representation exactly when the map intertwines on `V`.
* `Representation.baseChangeQuotSMulTopEquiv`: if `r` maps to `0` in `A`, the base change of `ρ`
  is the base change of its reduction `ρ.quotSMulTop r` modulo `r`.
* `TauCeti.baseChangeOfMulActionEquiv`: the base change of `R[X]` is `A[X]`.
* `TauCeti.baseChangeOfMulActionEquiv_one_tmul`: on `1 ⊗ x` the identification
  `A ⊗_R R[G] ≅ A[G]` extends the coefficients of `x` to `A`.
* `TauCeti.coeff_baseChangeOfMulActionEquiv_one_tmul`: the identification `A ⊗_R R[X] ≅ A[X]`
  maps `1 ⊗ v` to `v` with its coefficients mapped to `A`.
* `TauCeti.baseChangeComapEquiv`: the base change of the permutation module `X →₀ R` is `A[X]`.
* `Representation.baseChangeRestrictScalarsIntEquiv`: a `ZMod n`-representation is its own
  reduction, `ZMod n ⊗_ℤ ρ.restrictScalars ℤ ≅ ρ`.
* `TauCeti.baseChangeFDRepHom` and `TauCeti.baseChangeFDRep`: scalar extension of an equivariant
  map, and scalar extension as an additive functor `FDRep k G ⥤ FDRep k' G`.
* `TauCeti.baseChangeFDRepUnitIso` and `TauCeti.baseChangeFDRepTensorIso`: the comparison
  isomorphisms `k' ⊗[k] k ≅ k'` and `k' ⊗[k] (V ⊗ W) ≅ (k' ⊗[k] V) ⊗ (k' ⊗[k] W)`, which make the
  functor compatible with the monoidal structures.
-/

public section

section RepresentationBaseChange

open TensorProduct

universe u v w x

namespace Representation

noncomputable section

variable {G : Type w} {V : Type x} [Monoid G]

section BaseChange

variable {R : Type u} {A : Type v} [CommSemiring R] [Semiring A] [Algebra R A]
variable [AddCommMonoid V] [Module R V]

/-- Extend the scalars of a representation by base-changing each linear endomorphism. -/
def baseChange (A : Type v) [Semiring A] [Algebra R A]
    (ρ : Representation R G V) : Representation A G (A ⊗[R] V) :=
  ((Module.End.baseChangeHom R A V :
      Module.End R V →ₐ[R] Module.End A (A ⊗[R] V)) :
    Module.End R V →* Module.End A (A ⊗[R] V)).comp ρ

/-- The action of a base-changed representation is the base change of the original action. -/
@[simp]
theorem baseChange_apply (ρ : Representation R G V) (g : G) :
    baseChange A ρ g = (ρ g).baseChange A := by
  rw [baseChange, MonoidHom.comp_apply]
  rfl

end BaseChange

section AsAlgebraHom

variable {R : Type u} {A : Type v} [CommSemiring R] [CommSemiring A] [Algebra R A]
variable [AddCommMonoid V] [Module R V]

end AsAlgebraHom

section FixedVectors

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
variable [AddCommGroup V] [Module R V]

end FixedVectors

section Invariants

variable {G : Type w} [Group G]
variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]
variable [AddCommGroup V] [Module R V] [Module.Flat R A]

end Invariants

section Average

variable {G : Type w} [Group G] [Fintype G]
variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]
variable [Invertible (Fintype.card G : R)] [Invertible (Fintype.card G : A)]
variable [AddCommGroup V] [Module R V]

end Average

variable {R : Type u} {A : Type v} [CommSemiring R] [Semiring A] [Algebra R A]
variable [Module.Free R A] [AddCommMonoid V] [Module R V]

end

end Representation

section Character

variable {K : Type*} {L : Type*} [Field K] [Field L] [Algebra K L]
variable {V : Type*} [AddCommGroup V] [Module K V]

namespace Representation

end Representation

namespace FDRep

end FDRep

namespace TauCeti.ClassFunction

end TauCeti.ClassFunction

end Character

end RepresentationBaseChange

section BaseChangeConstructions

section Transport

open TensorProduct

variable {R : Type*} [CommSemiring R] {G : Type*} [Monoid G]
  {V W : Type*} [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
  {ρ : Representation R G V} {σ : Representation R G W}

namespace Representation.IntertwiningMap

end Representation.IntertwiningMap

namespace Representation.Equiv

end Representation.Equiv

namespace LinearMap

end LinearMap

end Transport

section QuotSMulTop

variable {R A G V : Type*} [CommRing R] [Ring A] [Algebra R A] [Monoid G] [AddCommGroup V]
  [Module R V]

namespace Representation

end Representation

end QuotSMulTop

section Intertwiner

open TensorProduct

variable {K : Type*} {L : Type*} [CommRing K] [CommRing L] [Algebra K L]
variable {G : Type*} [Monoid G]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable {W : Type*} [AddCommGroup W] [Module K W]

namespace Representation

variable [Module.Free K V] [Module.Finite K V]

end Representation

end Intertwiner

namespace TauCeti

section PermutationRepresentation

section PermutationModule

variable (R : Type*) [CommSemiring R] (A : Type*) [Semiring A] [Algebra R A]
  (G : Type*) [Monoid G] (X : Type*) [MulAction G X]

variable {R A X}

end PermutationModule

section Comap

attribute [local instance] Finsupp.comapSMul Finsupp.comapMulAction Finsupp.comapDistribMulAction -- port: `comapSMulCommClass` unused here

variable (R : Type*) [CommSemiring R] (A : Type*) [Semiring A] [Algebra R A]
  (G : Type*) [Monoid G] (X : Type*) [MulAction G X]

variable {R A X}

end Comap

end PermutationRepresentation

section FDRepBaseChange

open CategoryTheory MonoidalCategory TensorProduct

universe u v

variable {k : Type u} (k' : Type u) [CommRing k] [CommRing k'] [Algebra k k']
  {G : Type v} [Monoid G]

-- Proved by `TauCeti.baseChangeFDRepHom_hom_hom_hom` followed by
-- `LinearMap.baseChange_eq_ltensor`. This is the reading
-- `TauCeti.shortExact_map_baseChangeFDRep` needs, the flatness lemmas being stated for
-- `LinearMap.lTensor`.

-- The body is exposed because the type of `(baseChangeFDRep k').map φ` mentions
-- `(baseChangeFDRep k').obj`, so `TauCeti.baseChangeFDRep_map` does not even typecheck against an
-- opaque `obj`. The body of `TauCeti.baseChangeFDRepHom` remains unexposed, with its underlying
-- linear map described by `TauCeti.baseChangeFDRepHom_hom_hom_hom`.

-- Deliberately not a `simp` lemma: it is an equation between *objects* of `FDRep k' G`, which
-- has no business in the global `simp` set.

-- Deliberately not a `simp` lemma, for two independent reasons. At default priority it pre-empts
-- `Functor.map_id`, `Functor.map_comp` and `Functor.map_add`. And even at low priority, rewriting
-- with it leaves the surrounding implicit object arguments as `(baseChangeFDRep k').obj _`, while
-- the right-hand side has objects `FDRep.of _`; these agree only above reducible transparency, so
-- `eq_self` and `baseChangeFDRepHom_hom_hom_hom` no longer match.

end FDRepBaseChange

end TauCeti

end BaseChangeConstructions

/-! ### `ZMod n`-representations as their own reductions -/

open TensorProduct

namespace Representation

variable {n : ℕ} {G : Type*} [Monoid G] {W : Type*} [AddCommGroup W] [Module (ZMod n) W]

end Representation
