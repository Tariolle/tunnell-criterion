/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import TauCeti.Algebra.Module.ZLattice.Determinant
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Pseudo.Real
public import Backport.Patch.Mathlib.Algebra.Ring.GeomSum
public import Backport.Patch.Mathlib.Data.EReal.Basic
public import Backport.Patch.Mathlib.LinearAlgebra.Pi
public import Backport.Patch.Mathlib.SetTheory.Cardinal.Finite
public import Backport.Patch.Mathlib.SetTheory.Ordinal.Arithmetic
public import Backport.Patch.Mathlib.Topology.UniformSpace.Equiv


/-!
For a `ℤ`-submodule `L` of a real normed space `E` and a real number `t`, the *shell* of squared
norm `t` is the set of lattice vectors

`shell L t = {v ∈ L | ‖v‖² = t}`,

and the *representation number* `r_L(t)` is its cardinality. More generally, for `γ : E` the
shell of the translate `γ + L` is `cosetShell L γ t = {v ∈ L | ‖γ + v‖² = t}`, with cardinality
`r_{γ+L}(t)`. In a real inner product space these are the counts that the theta series
`Θ_L(τ) = ∑_{v ∈ L} e^{π i ‖v‖² τ}` and the coset theta series `θ_{γ+L}` expand: grouping the terms
by squared norm, `r_L(t)` is the coefficient of `e^{π i t τ}`. That identification is made in
`TauCeti.NumberTheory.ModularForms.ThetaSeries.QExpansion`.

The shells are sets with a finiteness theorem rather than `Finset`s, since membership is not
decidable and the finiteness is the content: for a discrete `L` in a proper space, such as a
finite-dimensional real normed space, every shell lies in a closed ball, which meets `L` in
finitely many points.

This file proves that every shell is finite and that only finitely many squared norms up to any
bound are represented, that `r_L(0) = 1` and that negative numbers are not represented; that
the representation numbers of a translate depend only on its coset (and so descend to
`DiscriminantGroup L`), are unchanged by `γ ↦ -γ`,
and are invariant under linear isometries; that an even lattice represents only even natural
numbers and an integral lattice only natural numbers, and that for an even lattice `L` and
`γ ∈ L^∨` the translate `γ + L` represents only numbers congruent to `‖γ‖²` modulo `2`; and that
for a full lattice `L` in a real normed space of dimension `n` the representation numbers grow at
most like `t^{n/2}`, from the count of lattice points in a ball, which is `O(R^n)`
(`ZLattice.ncard_closedBall_inter_isBigO`).

* `ZLattice.shell L t`: the lattice vectors of squared norm `t`.
* `ZLattice.representationNumber L t`: the number `r_L(t)` of lattice vectors of squared norm `t`.
* `ZLattice.cosetShell L γ t`: the lattice vectors `v` with `‖γ + v‖² = t`.
* `ZLattice.cosetRepresentationNumber L γ t`: their number `r_{γ+L}(t)`.
* `ZLattice.cosetRepresentationNumberClass L`: the coset representation number `r_γ(t)` descended
  to `γ : DiscriminantGroup L`.
* `ZLattice.representedNormsLE L t`: the squared norms `s ≤ t` represented by `L`.

* `ZLattice.finite_shell`, `ZLattice.finite_cosetShell`: shells of a discrete subgroup of a
  proper space are finite.
* `ZLattice.finite_representedNormsLE`: such a subgroup represents only finitely many squared
  norms up to any bound.
* `ZLattice.representationNumber_zero`: `r_L(0) = 1`.
* `ZLattice.representationNumber_span_one`: the integer lattice represents each positive square
  twice and no nonsquare natural number.
* `ZLattice.cosetRepresentationNumber_add_mem`, `ZLattice.cosetRepresentationNumberClass_mk`,
  `ZLattice.cosetRepresentationNumber_neg`: `r_{γ+L}` depends only on the coset `γ + L`, descends
  to `DiscriminantGroup L` (vanishing at `0` on nonzero classes), and `r_{-γ+L} = r_{γ+L}`.
* `ZLattice.representationNumber_comap`, `ZLattice.cosetRepresentationNumber_comap`: invariance
  under linear isometry equivalences.
* `ZLattice.IsEven.shell_eq_empty`, `ZLattice.IsIntegral.shell_eq_empty`: an even lattice has no
  vector of squared norm outside `2ℕ`, an integral lattice none outside `ℕ`.
* `ZLattice.IsEven.cosetShell_eq_empty`: for even `L` and `γ ∈ L^∨`, the translate `γ + L` has
  no vector of squared norm outside `‖γ‖² + 2ℤ`;
  `ZLattice.IsEven.cosetRepresentationNumber_div_eq_zero_of_not_modEq`: if moreover
  `N ‖γ‖² = 2 n`, then `r_{γ+L}(2m / N) = 0` unless `m ≡ n (mod N)`.
* `ZLattice.representationNumber_isBigO`: `r_L(t) = O(t^{n/2})` as `t → ∞`.

* J.-P. Serre, *A Course in Arithmetic*, Ch. VII §6.
* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Chapter 2, §2.3.
-/

public section

open Filter Asymptotics Metric Module MeasureTheory
open scoped RealInnerProductSpace
open scoped Pointwise

namespace ZLattice

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-! ### Shells and representation numbers -/

/-- The shell of squared norm `t` of `L`: the vectors `v ∈ L` with `‖v‖² = t`. It is finite when
`L` is discrete in a proper space (`ZLattice.finite_shell`). -/
def shell (L : Submodule ℤ E) (t : ℝ) : Set E :=
  {v | v ∈ L ∧ ‖v‖ ^ 2 = t}

/-- The representation number `r_L(t)`: the number of vectors of `L` of squared norm `t`. For a
discrete `L` in a proper space every shell is finite, so this is a genuine count. -/
noncomputable def representationNumber (L : Submodule ℤ E) (t : ℝ) : ℕ :=
  (shell L t).ncard

/-- The shell of squared norm `t` of the translate `γ + L`: the vectors `v ∈ L` with
`‖γ + v‖² = t`. For `γ` in the dual lattice these are the vectors of the coset `γ + L` of squared
norm `t`, translated back into `L`. -/
def cosetShell (L : Submodule ℤ E) (γ : E) (t : ℝ) : Set E :=
  {v | v ∈ L ∧ ‖γ + v‖ ^ 2 = t}

/-- The representation number `r_{γ+L}(t)` of the translate `γ + L`: the number of vectors
`v ∈ L` with `‖γ + v‖² = t`. -/
noncomputable def cosetRepresentationNumber (L : Submodule ℤ E) (γ : E) (t : ℝ) : ℕ :=
  (cosetShell L γ t).ncard

variable {L : Submodule ℤ E} {t : ℝ}

@[simp]
theorem mem_shell {v : E} : v ∈ shell L t ↔ v ∈ L ∧ ‖v‖ ^ 2 = t :=
  Iff.rfl

@[simp]
theorem mem_cosetShell {γ v : E} : v ∈ cosetShell L γ t ↔ v ∈ L ∧ ‖γ + v‖ ^ 2 = t :=
  Iff.rfl

variable (L)

theorem representationNumber_def (t : ℝ) : representationNumber L t = (shell L t).ncard :=
  (rfl)

theorem cosetRepresentationNumber_def (γ : E) (t : ℝ) :
    cosetRepresentationNumber L γ t = (cosetShell L γ t).ncard :=
  (rfl)

/-- The shells of the translate `0 + L` are the shells of `L`. -/
@[simp]
theorem cosetShell_zero_left (t : ℝ) : cosetShell L 0 t = shell L t := by
  ext v
  simp

@[simp]
theorem cosetRepresentationNumber_zero_left (t : ℝ) :
    cosetRepresentationNumber L 0 t = representationNumber L t := by
  rw [cosetRepresentationNumber_def, cosetShell_zero_left, representationNumber_def]

/-! ### Dependence on the coset -/

/-! ### Invariance under isometries -/

section Isometry

variable [NormedSpace ℝ E] [NormedSpace ℝ F] (e : F ≃ₗᵢ[ℝ] E)

end Isometry

/-! ### Finiteness -/

section Finite

variable [ProperSpace E] [DiscreteTopology L]

variable {L}

end Finite

/-! ### The represented squared norms up to a bound -/

section RepresentedNorms

variable {L}

variable (L) [ProperSpace E] [DiscreteTopology L]

end RepresentedNorms

/-! ### The represented numbers of even and integral lattices -/

variable {L}

section Inner

variable [InnerProductSpace ℝ E]

end Inner

/-! ### Coset representation numbers on the discriminant group -/

section DiscriminantGroup

variable [InnerProductSpace ℝ E]

end DiscriminantGroup

/-! ### Growth of the representation numbers -/

section Growth

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] (L) [DiscreteTopology L] [IsZLattice ℝ L]

end Growth

end ZLattice
