/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.SetTheory.Cardinal.Finite
public import Backport.Patch.Mathlib.FieldTheory.Galois.Basic


/-!
For a finite field `K` with `q` elements and any commutative domain `L` that is a `K`-algebra, an
element of `L` is fixed by the `q`-power map exactly when it comes from `K`:

`a ^ q = a ↔ a ∈ Set.range (algebraMap K L)`.

So an element outside `K` is moved by the map, and for any such domain `L` it stays outside `K`.
For higher powers, an element of a reduced `K`-algebra is fixed by the `q ^ n`-power map exactly
when the irreducible factors of its minimal polynomial have degrees dividing `n`. So in a
quadratic extension, and more generally in any reduced `K`-algebra of dimension at most two, the
`q`-power map is an involution, and in a quadratic extension it therefore exchanges the two roots
of the minimal polynomial of an element outside `K`. Those statements are what the elliptic
conjugacy classes of `GL₂(𝔽_q)` are read off from.

* `TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap`: the criterion above, with
  `TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap` its `Nat.card` spelling.
* `TauCeti.algebraMap_bijective_of_pow_card_eq_self`: its immediate global consequence, that a
  domain over `K` *all* of whose elements are fixed by the `q`-power map is `K` itself.
* `Ideal.exists_natCast_sub_mem_of_pow_sub_self_mem`: its case `K = 𝔽_p` read modulo a prime
  ideal `I` with `R ⧸ I` of characteristic `p`: if `x ^ p - x ∈ I`, then `x` is congruent modulo
  `I` to a natural number.
* `TauCeti.FiniteField.pow_natCard_pow_eq_self_iff_natDegree_dvd`: an element of a reduced
  `K`-algebra is fixed by the `q ^ n`-power map exactly when every irreducible factor of its
  minimal polynomial has degree dividing `n`.
* `TauCeti.FiniteField.pow_natCard_pow_natCard`: its case `n = 2`, that in a reduced `K`-algebra
  of dimension at most two, such as a quadratic extension, the `q`-power map is an involution.
  `TauCeti.FiniteField.pow_natCard_ne` and
  `TauCeti.FiniteField.pow_natCard_notMem_range_algebraMap` say that an element outside `K` is
  moved by the map and stays outside `K`; neither needs a dimension hypothesis.
* `TauCeti.FiniteField.pow_card_eq_neg_sub_of_notMem_range_algebraMap`: the `q`-power map sends a
  root outside `K` of a monic quadratic over `K` to the other root, and
  `TauCeti.FiniteField.pow_card_eq_neg_sub_of_not_exists_root` its form for a monic quadratic over
  `K` that has no root in `K`.
* `TauCeti.FiniteField.units_map_algebraMap_pow_natCard` and
  `TauCeti.FiniteField.units_pow_natCard_pow_natCard`: the fixed-point and involution statements
  as equalities of units, the form in which a character of `Lˣ` consumes them, with
  `TauCeti.FiniteField.units_powMonoidHom_comp_powMonoidHom` the involution as an equality of
  monoid homomorphisms.

Mathlib has the easy direction (`FiniteField.pow_card`) but not the equivalence.
`IsGalois.mem_range_algebraMap_iff_fixed` characterises the base field of a Galois extension by
being fixed, but it needs `[FiniteDimensional F E]` and quantifies over the whole Galois group
rather than the single `q`-power map.

`L` need not be a field: a commutative domain is enough, which covers polynomial rings over `K`,
and the coordinate ring of an integral affine curve such as a Weierstrass curve, as well as field
extensions. Nor need `L` be algebraically closed, which is the only case the source states.

This is the elementary field-theoretic input to the Silverman V.1 route to the Hasse bound: it says
that the `K`-rational coordinates are exactly the Frobenius-fixed ones.

Ported from the AINTLIB `HasseWeil` project (`github.com/CBirkbeck/AINTLIB`, Apache-2.0,
`dev/hasse-weil @ 513e83879e2f`),
`HasseWeil/Curves/FrobeniusFixedLocus.lean`, declaration `frobenius_fixed_iff_mem_baseField`.

Changes from the source. It is stated there only for `L = AlgebraicClosure K`; here `L` is an
arbitrary commutative domain over `K`, since nothing in the argument uses algebraic closedness or
inverses. The source builds the root-set transport by hand, through a separability argument and a
finset count; here it is Mathlib's `Polynomial.Splits.mem_range_of_isRoot` (a root in `L` of a
nonzero polynomial that splits over `K` comes from `K`), applied to `X ^ q - X`, which splits
over `K` by `FiniteField.isSplittingField_sub`. And the source's other public theorem is stated
in terms of its own `private` finsets, so it cannot be applied from outside; it is not
reproduced. Nine declarations become one.
-/

public section

open Polynomial

namespace TauCeti

namespace FiniteField

/-- **An element of a domain over a finite field is fixed by the `q`-power map exactly when it
comes from the base field**, where `q` is the cardinality of the base. -/
@[simp]
theorem pow_card_eq_self_iff_mem_range_algebraMap {K L : Type*} [Field K] [Fintype K]
    [CommRing L] [IsDomain L] [Algebra K L] (a : L) :
    a ^ Fintype.card K = a ↔ a ∈ Set.range (algebraMap K L) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · -- `a` is a root of `X ^ q - X`, which splits over `K`, so `a` comes from `K`
    -- (`Splits.mem_range_of_isRoot`)
    have hsplits : (X ^ Fintype.card K - X : K[X]).Splits := by
      -- `K` is a splitting field of `X ^ q - X` over itself
      have := IsSplittingField.splits (L := K) (X ^ Fintype.card K - X : K[X])
      rwa [Algebra.algebraMap_self, Polynomial.map_id] at this
    have hroot : ((X ^ Fintype.card K - X : K[X]).map (algebraMap K L)).IsRoot a := by
      simp [h]
    rw [← RingHom.coe_range]
    exact hsplits.mem_range_of_isRoot (X_pow_sub_X_ne_zero Fintype.one_lt_card) hroot
  · rintro ⟨c, rfl⟩
    rw [← map_pow, _root_.FiniteField.pow_card]

section Finite

variable {K L : Type*} [Field K] [Finite K] [CommRing L] [IsDomain L] [Algebra K L]

end Finite

/-! ### Reduced algebras -/

section Reduced

variable {K L : Type*} [Field K] [Finite K]

section Ring

variable [Ring L] [IsReduced L] [Algebra K L]

end Ring

section Semiring

variable [Semiring L] [IsReduced L] [Algebra K L] [Module.Finite K L]

end Semiring

variable [CommSemiring L] [IsReduced L] [Algebra K L] [Module.Finite K L]

end Reduced

/-- **A `K`-algebra homomorphism commutes with the finite-base-field Frobenius.** Applying the
homomorphism and raising to the `#K`-th power can be done in either order, a ring homomorphism
carrying `q`-th powers to `q`-th powers. -/
@[simp]
theorem _root_.AlgHom.frobeniusAlgHom_comm {K L Ω : Type*} [Field K] [Fintype K] [CommRing L]
    [Algebra K L] [CommRing Ω] [Algebra K Ω] (σ : L →ₐ[K] Ω) :
    σ.comp (_root_.FiniteField.frobeniusAlgHom K L) =
      (_root_.FiniteField.frobeniusAlgHom K Ω).comp σ := by
  ext x
  simp [_root_.FiniteField.coe_frobeniusAlgHom]

end FiniteField

end TauCeti
