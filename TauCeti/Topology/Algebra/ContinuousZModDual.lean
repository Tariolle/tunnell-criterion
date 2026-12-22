/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Instances.ZMod
public import Backport.Patch.Mathlib.Algebra.MonoidAlgebra.Defs
public import Backport.Patch.Mathlib.Data.Matrix.Basic
public import Backport.Patch.Mathlib.Data.Sym.Sym2
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.GroupTheory.Subgroup.Simple
public import Backport.Patch.Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Backport.Patch.Mathlib.RingTheory.Ideal.Maps
public import Backport.Patch.Mathlib.SetTheory.Ordinal.Arithmetic
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
The continuous characters of a topological group with values in the multiplicative encoding
`Multiplicative (ZMod n)` of `ZMod n` form a commutative group, written additively as the
**continuous `ZMod n`-dual** `TauCeti.continuousZModDual n G`. Scalar `n` kills the target, hence
the character group as well, so the dual is a `ZMod n`-module; for a prime `p` it is an
`𝔽_p`-vector space, the discrete companion of a compact `𝔽_p`-vector group.

When the group is itself commutative with a `ZMod p`-module structure on its additive copy — for a
prime `p`, an elementary abelian group — a continuous character of it is in particular a linear
functional on that module, so `TauCeti.continuousZModDualToDual` reads the continuous dual inside
the algebraic dual, injectively.

* `TauCeti.continuousZModDual`: the group of continuous `ZMod n`-valued characters of a topological
  group, written additively; for a prime `p` it is the continuous `𝔽_p`-dual.
* `TauCeti.continuousZModDualKer`: the common kernel of the continuous `ZMod n`-characters, when
  there are finitely many of them, as an open normal subgroup.
* `TauCeti.continuousZModDual.evalₗ`: evaluation at a point, as a linear functional on the dual.
* `TauCeti.continuousZModHom.evalₗ`: evaluation at a point, as a linear map on continuous
  homomorphisms into a `ZMod n`-module.
* `TauCeti.continuousZModDualTensorEquiv`: for a finite free discrete `ZMod n`-module `A` (for
  prime `n = p`, any finite-dimensional discrete `𝔽_p`-vector space), evaluation identifies
  `continuousZModDual n G ⊗ A` with the continuous homomorphisms `G → A`.
* `ContinuousMonoidHom.continuousZModDualMap`: precomposition with a continuous homomorphism, the
  transpose map between continuous duals.
  The transpose of a topological group isomorphism is bijective
  (`ContinuousMulEquiv.continuousZModDualMap_bijective`).
* `TauCeti.continuousZModDualToDual`: a continuous `ZMod p`-valued character of a commutative group
  whose additive copy is a `ZMod p`-module, read as a linear functional on that module.
-/

public section

namespace TauCeti

universe u



section Tensor

open scoped TensorProduct

universe v

variable {n : ℕ} {G : Type u} [Group G] [TopologicalSpace G]
  {A : Type v} [AddCommGroup A] [Module (ZMod n) A] [TopologicalSpace A]

section

variable [IsTopologicalAddGroup A]

end

variable [IsTopologicalAddGroup A]

variable [DiscreteTopology A] {ι : Type*}

variable [Module.Free (ZMod n) A] [Module.Finite (ZMod n) A]

end Tensor

section ToDual

variable {p : ℕ} {W : Type u} [CommGroup W] [TopologicalSpace W]
  [Module (ZMod p) (Additive W)]

end ToDual

end TauCeti
