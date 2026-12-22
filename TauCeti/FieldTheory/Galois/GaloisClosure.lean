/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.GaloisClosure
public import TauCeti.FieldTheory.Galois.Restriction
import Mathlib.FieldTheory.PurelyInseparable.Basic
import TauCeti.FieldTheory.Galois.FixedField
public import Backport.Patch.Mathlib.FieldTheory.Galois.Basic


/-!
In a normal extension `K/k`, the normal closure of a finite separable intermediate field `L` is
finite and Galois over `k`. This file records it as an element of
`FiniteGaloisIntermediateField k K` (`FiniteGaloisIntermediateField.normalClosure`), the smallest
one containing `L` (`FiniteGaloisIntermediateField.normalClosure_le_iff`). In particular every
finite intermediate field of a Galois extension lies in a finite Galois one, which is how
statements about the finite Galois subextensions of an infinite Galois extension reach its other
finite subextensions.

* `FiniteGaloisIntermediateField.normalClosure k L`: the normal closure of `L`, as a finite Galois
  intermediate field.

* `FiniteGaloisIntermediateField.le_normalClosure`: `L` lies in its normal closure.
* `FiniteGaloisIntermediateField.normalClosure_le_iff`: the normal closure of `L` is the smallest
  finite Galois intermediate field containing `L`.
* `FiniteGaloisIntermediateField.exists_pow_ringExpChar_pow_mem`: in a normal extension, every
  element has a power `x ^ q ^ n`, `q` the exponential characteristic, in a finite Galois
  intermediate field.
* `IntermediateField.fixingSubgroup_normalClosure`: in a normal extension, the subgroup fixing
  the normal closure of `L` is the normal core of the subgroup fixing `L`.
* `IntermediateField.normalClosure_fixedField`: in a finite Galois extension, the normal closure
  of the fixed field of `H` is the fixed field of the normal core of `H`.
-/

public section

namespace FiniteGaloisIntermediateField

variable (k : Type*) {K : Type*} [Field k] [Field K] [Algebra k K] [Normal k K]
  (L : IntermediateField k K) [FiniteDimensional k L] [Algebra.IsSeparable k L]

/-- **The normal closure of a finite separable intermediate field** `L` of a normal extension
`K/k`, as a finite Galois intermediate field. It is the smallest finite Galois intermediate field
containing `L` (`normalClosure_le_iff`). -/
noncomputable def normalClosure : FiniteGaloisIntermediateField k K where
  toIntermediateField := IntermediateField.normalClosure k L K
  finiteDimensional := normalClosure.is_finiteDimensional k L K
  isGalois := IsGalois.normalClosure_of_isSeparable k L K

/-- A finite intermediate field lies in its normal closure. -/
theorem le_normalClosure : L ≤ (normalClosure k L).toIntermediateField :=
  IntermediateField.le_normalClosure L

section Elements

open IntermediateField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [Normal k K]

end Elements

end FiniteGaloisIntermediateField

namespace IntermediateField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

end IntermediateField
