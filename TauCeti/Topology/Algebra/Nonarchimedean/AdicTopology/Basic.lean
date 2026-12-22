/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck, The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Algebra.Ring.Ideal
public import Mathlib.RingTheory.Finiteness.Ideal
public import TauCeti.RingTheory.Ideal.Maps
import Mathlib.Algebra.Group.Idempotent
import TauCeti.Topology.Discrete
public import Backport.Patch.Mathlib.Algebra.MonoidAlgebra.Defs
public import Backport.Patch.Mathlib.LinearAlgebra.Pi
public import Backport.Patch.Mathlib.RingTheory.Ideal.Maps
public import Backport.Patch.Mathlib.Topology.UniformSpace.Equiv


/-!
For an ideal `I` of a commutative ring `R`, Mathlib's `Ideal.openAddSubgroup` records that each
power `I ^ n` is an open additive subgroup **of `R` carried with the topology `I.adicTopology`**.
A ring is usually met the other way round: it comes with a topology already, and `IsAdic I` is
the statement that this topology *is* the `I`-adic one. The results here transport such facts
across that equation — the openness, the complementary closedness, and the topological
nilpotence of the elements of `I` — so that a ring satisfying `IsAdic I` may be used directly.

Closedness is the form these are wanted in: an infinite sum all of whose terms lie in `I ^ n`
again lies in `I ^ n`, because `I ^ n` is closed and `tsum_mem` applies. That is how a power
series evaluated at arguments of `I ^ n` is confined to `I ^ n`, in
`TauCeti.RingTheory.MvPowerSeries.Evaluation.Basic`.

* `IsAdic.comap` : an adic topology transports along an inducing ring equivalence, without
  separate assumptions that either ring has continuous operations.
* `IsAdic.isOpen_pow` : in a ring whose topology is `I`-adic, every power of `I` is open.
* `IsAdic.isOpen_iff_le_of_isRadical` : in a ring whose topology is `I`-adic, a radical ideal is
  open if and only if it contains `I`.
* `IsAdic.isClosed_pow` : in a ring whose topology is `I`-adic, every power of `I` is closed —
  an open additive subgroup of a topological group being closed.
* `IsAdic.tendsto_zero_of_mem_pow` : a family whose members lie in growing powers of `I` tends to
  zero, provided the exponents tend to infinity.
* `IsAdic.isTopologicallyNilpotent_of_mem` : in a ring whose topology is `I`-adic, every element
  of `I` is topologically nilpotent.
* `IsAdic.isTopologicallyNilpotent_iff_mem_radical` : conversely, a topologically nilpotent
  element has a power in `I`, so the topologically nilpotent elements are exactly the radical
  of `I`.
* `IsAdic.isLinearTopology` : a ring whose topology is `I`-adic is linearly topologized, the
  `IsAdic` counterpart of `Ideal.isLinearTopology`.
* `IsAdic.map_of_isOpenQuotientMap` : an open quotient ring map transports an adic
  topology to the adic topology of the extended ideal, without finite generation or completeness.
* `IsAdic.isOpenQuotientMap_of_surjective` : conversely, a surjection onto a ring with the adic
  topology of the extended ideal is an open quotient map.
* `IsAdic.continuous_of_map_le_radical` : a ring homomorphism from an `I`-adic ring to a `J`-adic
  ring is continuous when it carries the finitely generated ideal `I` into the radical of `J`.
* `IsAdic.continuous_iff_map_le_radical` and
  `IsAdic.continuous_iff_forall_isTopologicallyNilpotent` : when the source has a finitely
  generated ideal of definition, continuity can be tested on arbitrary ideals of definition.
* `IsAdic.continuous_iff_exists_pos_pow_map_le` : a ring homomorphism between adic rings is
  continuous iff `(I ^ k).map f ≤ J` for some `k > 0` (no finite generation or completeness).
* `IsAdic.of_radical_eq` and `Ideal.adicTopology_eq_of_radical_eq` : finitely generated ideals
  with the same radical define the same adic topology.
* `IsAdic.isAdic_iff_isOpen_and_exists_pow_le` : an ideal of definition is characterized by
  openness and containment of one of its powers in a fixed ideal of definition.
* `IsAdic.exists_pow_succ_le` : some positive power of an ideal of definition lies in any open
  ideal.
* `IsAdic.exists_pow_succ_le_comap` : a continuous ring homomorphism carries some positive power
  of an ideal of definition into any open ideal of its target.
* `IsAdic.radical_eq`, `IsAdic.le_radical`, and `IsAdic.radical` : ideals of definition have
  the same radical, and a finitely generated radical is the largest ideal of definition.
* `Ideal.adicTopology_eq_iInf_induced`, `Ideal.adicTopology_eq_iInf_induced_pow`, and
  `IsAdic.eq_iInf_induced` : `I.adicTopology` (and any `I`-adic topology) is the initial topology
  induced by the quotient maps `R → R ⧸ I ^ (n + 1)` (or `R → R ⧸ I ^ n`) into discrete rings.

Adapted from Michael Stoll's `EllipticCurves` (`github.com/MichaelStollBayreuth/EllipticCurves`,
Apache-2.0) at commit `66889eada51a74c2f5dfb7fb5909b0b5a0a2d96e`, file
`EllipticCurves/Mathlib/Chabauty/AdicTopology.lean`, where these appear under the same names
among that development's Mathlib-bound material. That file describes its contents as the
`IsAdic` counterparts of `Ideal.isLinearTopology` and `WithIdeal.isTopologicallyNilpotent_of_mem`,
which is the reading taken here.

The ideal-of-definition criterion and the results about radicals additionally follow
A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique I*, Ch. 0, §§7.1.4–7.1.7.
The open-quotient transport theorem follows Ch. 0, (7.3.5), and the initial-topology
characterization via discrete quotients follows N. Bourbaki, *Commutative Algebra*, Ch. III, §2,
no. 6.
-/

public section

namespace IsAdic

variable {R : Type*} [CommRing R] [TopologicalSpace R] {I : Ideal R}

/-- In a ring whose topology is the `I`-adic one, every power of `I` is open. -/
theorem isOpen_pow (hI : IsAdic I) (n : ℕ) : IsOpen ((I ^ n : Ideal R) : Set R) :=
  letI := I.adicTopology
  hI ▸ (I.openAddSubgroup n).isOpen

/-- In a ring whose topology is the `I`-adic one, every power of `I` is closed: it is an open
additive subgroup, and an open subgroup of a topological group is closed. -/
theorem isClosed_pow (hI : IsAdic I) (n : ℕ) : IsClosed ((I ^ n : Ideal R) : Set R) :=
  have : NonarchimedeanRing R := hI ▸ I.nonarchimedean
  AddSubgroup.isClosed_of_isOpen (I ^ n).toAddSubgroup (hI.isOpen_pow n)

open Filter Topology in
/-- In a ring whose topology is the `I`-adic one, a family whose members lie in growing powers of
`I` tends to zero, provided the exponents tend to infinity. Only eventual membership is needed,
since convergence along `l` cannot see failures outside an `l`-large set; a pointwise caller
supplies `Filter.Eventually.of_forall`. The index filter is arbitrary: `atTop` for a sequence,
`cofinite` for the decay condition of `MvPowerSeries.HasEval`. For the powers of a single element
of `I` use `IsAdic.isTopologicallyNilpotent_of_mem` instead. -/
theorem tendsto_zero_of_mem_pow (hI : IsAdic I) {γ : Type*} {l : Filter γ} {g : γ → R} {e : γ → ℕ}
    (hg : ∀ᶠ i in l, g i ∈ I ^ e i) (he : Tendsto e l atTop) : Tendsto g l (𝓝 0) :=
  hI.hasBasis_nhds_zero.tendsto_right_iff.2 fun k _ ↦ by
    filter_upwards [hg, he.eventually_ge_atTop k] with i hi hik
    exact Ideal.pow_le_pow_right hik hi

/-- In a ring whose topology is the `I`-adic one, every element of `I` is topologically
nilpotent. -/
theorem isTopologicallyNilpotent_of_mem (hI : IsAdic I) {a : R} (ha : a ∈ I) :
    IsTopologicallyNilpotent a :=
  hI.tendsto_zero_of_mem_pow (.of_forall (Ideal.pow_mem_pow ha)) Filter.tendsto_id

/-- A ring whose topology is the `I`-adic one is linearly topologized: the powers of `I` form a
neighbourhood basis of zero consisting of ideals. This is the `IsAdic` counterpart of
`Ideal.isLinearTopology`. -/
theorem isLinearTopology (hI : IsAdic I) : IsLinearTopology R R :=
  hI ▸ I.isLinearTopology

end IsAdic

section InitialTopology

open Filter Topology

namespace Ideal

variable {R : Type*} [CommRing R]

end Ideal

namespace IsAdic

variable {R : Type*} [CommRing R] [TopologicalSpace R] {I : Ideal R}

end IsAdic

end InitialTopology
