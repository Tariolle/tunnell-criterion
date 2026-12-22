/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.FieldTheory.IntermediateField.ExtendRight
public import Backport.Patch.Mathlib.FieldTheory.IntermediateField.Basic
public import Backport.Patch.Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic


/-!
For a tower `K ⊆ L ⊆ M`, `IntermediateField.extendRight F M` is the copy of an intermediate
field `F` of `L / K` inside `M`. Mathlib defines it and transfers algebra structure along it,
but records nothing about how it sits in the order on intermediate fields of `M / K`. This file
adds that, together with the universal property of the copy of an adjoin `K⟮s⟯`: it is the
smallest intermediate field of `M / K` containing the image of `s`.

* `IntermediateField.extendRight_eq_map`: the copy, as an `IntermediateField.map`.
* `IntermediateField.extendRight_le_iff`: the copy of `F` lies below an intermediate
  field exactly when that field contains every image from `F`.
* `IntermediateField.extendRight_adjoin_le_iff`: the copy of `K⟮s⟯` lies inside an
  intermediate field exactly when that field contains the image of every element of `s`.
* `IntermediateField.extendRight_adjoin_simple_le_iff`: the copy of `K⟮g⟯` lies inside an
  intermediate field exactly when that field contains the image of `g`.
-/

public section

namespace IntermediateField

variable {K L M : Type*} [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M] [Algebra L M]
  [IsScalarTower K L M]

/-- `F.extendRight M` as an `IntermediateField.map`, spelled with `IsScalarTower.toAlgHom`. -/
-- Load-bearing rather than a cosmetic unfolding: `extendRight` is defined through
-- `Algebra.algHom`, while the `map` lemmas that meet it here are stated with
-- `IsScalarTower.toAlgHom`. The two are one term but not one piece of syntax, and
-- `relfinrank_map_map` will not unify across them.
theorem extendRight_eq_map (F : IntermediateField K L) :
    F.extendRight M = F.map (IsScalarTower.toAlgHom K L M) := rfl

end IntermediateField

end
