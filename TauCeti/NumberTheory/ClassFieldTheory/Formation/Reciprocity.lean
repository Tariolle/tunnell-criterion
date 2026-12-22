/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Abelianization.Finite
public import Mathlib.Order.Closure
public import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.GroupTheory.QuotientGroup.ThirdIso
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.Restriction
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.ArtinMap
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.GroundNorm
public import TauCeti.NumberTheory.ClassFieldTheory.Formation.Refinement
public import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Separation.Connected
public import Backport.Patch.Mathlib.Algebra.Ring.Subsemiring.Basic
public import Backport.Patch.Mathlib.GroupTheory.Index
public import Backport.Patch.Mathlib.Topology.Constructions


/-!
Let `cf` be a class formation on a formation `F` over a profinite group `G`, with ground level
`A^G`. An open normal subgroup `V` of `G` cuts out the layer `V ◁ G`, whose norm subgroup
`F.normSubgroup V ⊆ A^G` is read in the common ground level. When the layer is abelian, that is
when `G ⧸ V` is commutative, the Artin map of the layer needs no abelianization: it is a
surjection `A^G → G ⧸ V` onto the Galois group of the layer itself
(`ClassFormation.abelianArtinMap`), with kernel the norm subgroup
(`ClassFormation.ker_abelianArtinMap`). In particular the norm subgroup has index the degree
`[G : V]` (`ClassFormation.index_normSubgroup`).

For abelian `U ≤ V` the Artin symbol in `G ⧸ V` is the image of the one in `G ⧸ U`
(`ClassFormation.galHom_abelianArtinMap`). So, inside one finite abelian quotient `G ⧸ U`, the
norm subgroups of all layers between `U` and `G` are the preimages of the corresponding subgroups
of `G ⧸ U` (`ClassFormation.toAddSubgroup_normSubgroup_eq_comap`). This turns the lattice of norm
subgroups into the lattice of subgroups of a finite abelian group:

* the compositum of a layer with an abelian layer has the intersection of their norm subgroups as
  its norm subgroup (`ClassFormation.normSubgroup_inf_of_isAbelian`);
* the intersection of any two layers has the sum of their norm subgroups as its norm subgroup
  (`ClassFormation.normSubgroup_sup`; by norm limitation no abelianity is needed);
* a layer lies below an abelian layer exactly when its norm subgroup lies in that of the abelian
  layer (`ClassFormation.normSubgroup_le_iff_of_isAbelian`), so an abelian layer is determined by
  its norm subgroup (`ClassFormation.eq_of_normSubgroup_eq_of_isAbelian`);
* **upward closure**: a subgroup of `A^G` containing the norm subgroup of a layer is the norm
  subgroup of an abelian layer (`ClassFormation.exists_abelianLayer_normSubgroup_eq_of_le`), and
  so is one containing the norm group of any open subgroup, normal or not
  (`ClassFormation.exists_abelianLayer_normSubgroup_eq_of_range_levelNorm_le`);
* **descent along a finite extension**: a subgroup of `A^G` whose preimage under the norm from an
  open subgroup `U` contains the norm subgroup of a layer over `U` is the norm subgroup of an
  abelian layer of `G`
  (`ClassFormation.exists_abelianLayer_normSubgroup_eq_of_normSubgroup_le_comap`).

None of these is an existence theorem: the class-formation axioms do not say which subgroups of
`A^G` contain a norm subgroup. The local and global class-field correspondences combine these
statements with the arithmetic existence theorems of their own settings.

* `TauCeti.ClassFieldTheory.ClassFormation.abelianArtinMap`: the Artin map `A^G → G ⧸ V` of an
  abelian layer, written additively.

* `TauCeti.ClassFieldTheory.ClassFormation.ker_abelianArtinMap` and
  `TauCeti.ClassFieldTheory.ClassFormation.surjective_abelianArtinMap`: reciprocity for an
  abelian layer, `A^G / N(V) ≃ G ⧸ V`.
* `TauCeti.ClassFieldTheory.ClassFormation.index_normSubgroup`: `[A^G : N(V)] = [G : V]` for an
  abelian layer.
* `TauCeti.ClassFieldTheory.ClassFormation.normSubgroup_inf_of_isAbelian` and
  `TauCeti.ClassFieldTheory.ClassFormation.normSubgroup_sup`: the lattice laws.
* `TauCeti.ClassFieldTheory.ClassFormation.normSubgroup_le_iff_of_isAbelian`: layers are ordered
  against an abelian layer by their norm subgroups.
* `TauCeti.ClassFieldTheory.ClassFormation.exists_abelianLayer_normSubgroup_eq_of_le`: upward
  closure of norm subgroups.
* `ClassFormation.exists_abelianLayer_normSubgroup_eq_of_range_levelNorm_le`: upward closure
  from the norm group of an open subgroup.
* `ClassFormation.exists_abelianLayer_normSubgroup_eq_of_normSubgroup_le_comap`: descent of norm
  subgroups along a finite extension.

* E. Artin and J. Tate, *Class Field Theory*, Chapter XIV, §6.
* J. S. Milne, *Class Field Theory*, Chapter VII, Lemmas 9.1 and 9.4.
* J.-P. Serre, *Local Fields*, Chapter XIV, §6.
-/

public noncomputable section

namespace TauCeti.ClassFieldTheory.ClassFormation

open NormalLayer
open LayerRefinement (galHom_ofOpenNormal_mk_eq_one_iff)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {F : Formation G} (cf : ClassFormation F)

/-! ### Reciprocity onto the Galois group of an abelian layer -/

section Reciprocity

variable {V : OpenNormalSubgroup G}

end Reciprocity

/-! ### Norm subgroups through a common abelian refinement -/

section Refinement

variable {U V : OpenNormalSubgroup G}

end Refinement

/-! ### Composita and intersections -/

section Lattice

variable {V W : OpenNormalSubgroup G}

/-! ### Abelian layers are determined by their norm subgroups -/

end Lattice

/-! ### Upward closure -/

end TauCeti.ClassFieldTheory.ClassFormation
