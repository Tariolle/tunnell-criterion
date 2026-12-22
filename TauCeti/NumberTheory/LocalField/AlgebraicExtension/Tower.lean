/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic


/-!
For a tower `M/L/K`, where `K` and `L` are nonarchimedean local fields and `M/K` is algebraic,
the valuative relation and topology constructed on `M` do not depend on whether the construction
starts from `K` or from `L`. Thus constructions on algebraic subextensions can be compared without
postulating compatible structures on the top field.

The norms themselves are not asserted equal: the normalized absolute values on `K` and `L`
can have different normalizations. Uniqueness of the extended valuative relation identifies
their orders, and hence their topologies.

* `TauCeti.algebraicExtensionValuativeRel_tower`: equality of the constructed valuative relations.
* `TauCeti.algebraicExtensionNormedFieldTopology_tower`: equality of the constructed topologies.
* `TauCeti.algebraicExtension_valuativeExtension_tower`: the construction over `K` also extends
  the valuative relation on `L`.

* J. Neukirch, *Algebraic Number Theory*, Chapter II, §4 (uniqueness of extended valuations).
-/

public section

namespace TauCeti

variable (K L M : Type*)
  [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L]
  [Field M] [Algebra K M] [Algebra L M] [IsScalarTower K L M] [Algebra.IsAlgebraic K M]

omit [TopologicalSpace L] [IsNonarchimedeanLocalField L] in
/-- With the valuative relation constructed directly over `K`, the top field of an algebraic
tower is a valuative extension of the intermediate field as well. No topology or local-field
structure on the intermediate field is needed. -/
theorem algebraicExtension_valuativeExtension_tower :
    let _ := algebraicExtensionValuativeRel K M
    ValuativeExtension L M := by
  have := Algebra.IsAlgebraic.tower_bot K L M
  let _ := algebraicExtensionValuativeRel K M
  have := algebraicExtension_valuativeExtension K M
  exact ValuativeExtension.of_isScalarTower (K := K) (M := L) (N := M)

end TauCeti
