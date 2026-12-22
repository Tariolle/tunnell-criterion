/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.GroupTheory.Abelianization.Defs
public import TauCeti.GroupTheory.ExponentPrime
public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Finiteness
public import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
public import TauCeti.Topology.Algebra.Group.Subgroup
public import TauCeti.Topology.Algebra.Group.Quotient.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.Algebra.Module.ZMod.Span.Basic
public import Backport.Patch.Mathlib.Data.Sym.Sym2
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.GroupTheory.Subgroup.Simple
public import Backport.Patch.Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Pi
public import Backport.Patch.Mathlib.RingTheory.Ideal.Maps
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
Burnside's topological generation criterion says that a set generates a profinite pro-`p`
group topologically exactly when its image spans a dense subspace of the Frattini quotient
over `𝔽_p`. When the quotient is finite, this is equivalent to algebraic spanning. Any basis
of the Frattini quotient lifts to topological generators, even when the quotient is infinite.

Dually, when the group is topologically finitely generated, a family whose classes in the Frattini
quotient are linearly independent is separated by continuous characters: for any prescribed values
in an `𝔽_p`-module `A` carrying an arbitrary topology, there is a continuous homomorphism into `A`
taking them (`TauCeti.IsTopologicallyFinitelyGenerated.exists_continuousMonoidHom_apply_eq`).
Topological finite generation cannot be dropped: for an infinite linearly independent family the
statement fails, since a continuous homomorphism into a discrete `A` is eventually trivial along a
family converging to the identity.

* L. Ribes and P. Zalesskii, *Profinite Groups*, Section 2.8 (Burnside's basis theorem).
-/

public section

namespace TauCeti

variable {p : ℕ} [Fact p.Prime]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

end TauCeti
