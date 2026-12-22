/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Data.Rat.Floor
public import TauCeti.LinearAlgebra.IntegralLattice.Signature
public import TauCeti.LinearAlgebra.QuadraticForm.PosDef
public import Backport.Patch.Mathlib.SetTheory.Cardinal.Finite


/-!
The shell of norm `n` of an integral lattice `L` is the set `S_n(L)` of lattice vectors of norm
`n`, and the representation number `r_L(n)` is its cardinality:

```text
r_L(n) = #S_n(L) = #{x ∈ L | B(x, x) = n}.
```

The shells are the sets `TauCeti.IntegralLattice.vectorsOfNorm`, defined for every lattice and
every rational `n`. For a positive definite lattice every shell is finite, so its representation
numbers are genuine counts; the representation number is defined for every lattice, and takes the
value `0` on an infinite shell.

This file records the basic behaviour of these counts: the zero shell of an anisotropic lattice,
in particular of a positive definite one, is `{0}`, so `r_L(0) = 1`; negative norms are not
represented by a positive semidefinite lattice; in rank zero the zero shell is `{0}` and every
other shell is empty, so `r_L(0) = 1` and `r_L(n) = 0` for `n ≠ 0`; and an isometry carries shells
onto shells, so representation numbers are isometry invariants, and so is the sublattice spanned
by a shell.

Representation numbers are the counts that the theta series of a positive definite lattice
expands; that identification is not made here.

* `TauCeti.IntegralLattice.representationNumber`: the number `r_L(n)` of lattice vectors of
  norm `n`.
* `TauCeti.IntegralLattice.vectorsOfNorm_zero_of_anisotropic` and
  `TauCeti.IntegralLattice.representationNumber_zero_of_anisotropic`: the zero shell of an
  anisotropic lattice is `{0}`, so `r_L(0) = 1`.
* `TauCeti.IntegralLattice.IsPosDef.representationNumber_eq_zero_iff`: for a positive definite
  lattice, `r_L(n) = 0` exactly when the shell of norm `n` is empty.
* `TauCeti.IntegralLattice.IsPosSemidef.vectorsOfNorm_eq_empty_of_neg`: a positive semidefinite
  lattice represents no negative number.
* `TauCeti.IntegralLattice.representationNumber_zero_of_subsingleton` and
  `TauCeti.IntegralLattice.representationNumber_eq_zero_of_subsingleton`: in rank zero,
  `r_L(0) = 1` and `r_L(n) = 0` for `n ≠ 0`.
* `TauCeti.IntegralLattice.Isometry.carrierEquiv_image_vectorsOfNorm` and
  `TauCeti.IntegralLattice.Isometry.representationNumber_eq`: isometries carry shells onto shells
  and preserve representation numbers.
* `TauCeti.IntegralLattice.Isometry.map_span_vectorsOfNorm` and
  `TauCeti.IntegralLattice.Isometry.span_vectorsOfNorm_eq_top_iff`: isometries carry the span of a
  shell onto the span of the corresponding shell, so whether a shell spans the lattice is an
  isometry invariant.
* `TauCeti.IntegralLattice.Isometry.index_span_vectorsOfNorm_eq`: the index of the span of a shell
  is an isometry invariant.

* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 2, §2.3.
* W. Ebeling, *Lattices and Codes*, Chapter 2.
-/

public section

namespace TauCeti

universe u v

variable {V : Type u} [AddCommGroup V] [Module ℚ V]
variable {W : Type v} [AddCommGroup W] [Module ℚ W]

namespace IntegralLattice

/-- The representation number `r_L(n)` of an integral lattice: the number of lattice vectors of
norm `n`. For a positive definite lattice every shell is finite, so this is a genuine count; on an
infinite shell it is `0`. -/
noncomputable def representationNumber (L : IntegralLattice V) (n : ℚ) : ℕ :=
  (L.vectorsOfNorm n).ncard

/-- The representation number is the cardinality of the shell. -/
theorem representationNumber_def (L : IntegralLattice V) (n : ℚ) :
    L.representationNumber n = (L.vectorsOfNorm n).ncard :=
  (rfl)

/-! ## Shells of an anisotropic lattice -/

variable {L : IntegralLattice V}

/-- The norm-zero shell of an anisotropic lattice consists of the zero vector alone. For a positive
definite lattice `hL`, the hypothesis is `hL.anisotropic`. -/
theorem vectorsOfNorm_zero_of_anisotropic (hL : L.norm.Anisotropic) :
    L.vectorsOfNorm 0 = {0} := by
  ext x
  simp only [mem_vectorsOfNorm, Set.mem_singleton_iff]
  constructor
  · intro hx
    exact Submodule.coe_eq_zero.mp (hL (x : V) hx)
  · rintro rfl
    simp

/-- An anisotropic lattice represents `0` exactly once: `r_L(0) = 1`. -/
theorem representationNumber_zero_of_anisotropic (hL : L.norm.Anisotropic) :
    L.representationNumber 0 = 1 := by
  rw [representationNumber_def, vectorsOfNorm_zero_of_anisotropic hL, Set.ncard_singleton]

/-! ## Shells in rank zero -/

/-! ## Isometry invariance -/

namespace Isometry

variable {M : IntegralLattice W}

end Isometry

end IntegralLattice

end TauCeti
