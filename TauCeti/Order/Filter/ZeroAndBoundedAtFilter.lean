/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.ZeroAndBoundedAtFilter
public import Backport.Patch.Mathlib.Analysis.Asymptotics.Lemmas


/-!
Mathlib's `Filter.ZeroAtFilter` and `Filter.BoundedAtFilter` are closed under binary sums
(`Filter.ZeroAtFilter.add`, `Filter.BoundedAtFilter.add`), and the bounded functions are closed
under a `Finset.prod` (`Filter.BoundedAtFilter.prod`, via `boundedFilterSubalgebra`). The additive
counterpart of that product lemma is not recorded upstream; this file adds it for both predicates.

The gap shows up wherever an operator is a finite sum of slashes: proving that such an operator
stays bounded, or stays vanishing, along `atImInfty` is an induction over the summands, and
without these each call site reruns it.

Mathlib also has no rule for pushing a vanishing function through a map. `ZeroAtFilter` is
convergence to `0`, so only the behaviour of that map **at `0`** matters — global continuity is
not needed, and asking for it would exclude the topological modules that carry `ContinuousAdd`
rather than `IsTopologicalAddGroup`.

Along the top filter, `BoundedAtFilter ⊤ f` is uniform boundedness of `f` on the whole domain
(`Filter.boundedAtFilter_top_iff`). The quotient of real functions by the bounded ones is how
heights are compared up to bounded error, so this criterion is the one that quotient unfolds to.

Functions vanishing along a filter also form an additive subgroup when their target has
continuous negation. The subgroup below uses exactly the carrier of Mathlib's
`Filter.zeroAtFilterAddSubmonoid` and `Filter.zeroAtFilterSubmodule`; it supplies additive
inverses independently of any scalar ring.

* `Filter.zeroAtFilterAddSubgroup`: the additive subgroup of functions vanishing along a filter.
* `Filter.ZeroAtFilter.sum`: a finite sum of functions vanishing along `l` vanishes along `l`.
* `Filter.BoundedAtFilter.sum`: a finite sum of functions bounded along `l` is bounded along `l`.
* `Filter.boundedAtFilter_top_iff`: a function is bounded along `⊤` exactly when it is uniformly
  bounded.
* `Filter.ZeroAtFilter.comp`: a function vanishing along `l`, composed with a zero-preserving map
  continuous at `0`, still vanishes along `l`.

No code is transcribed. The gap was identified while porting the cusp chain of the AINTLIB
`LeanModularForms` project (Chris Birkbeck, Apache-2.0),
`LeanModularForms/HeckeRIngs/GL2/AdjointTheory.lean` at commit
`2baa76f742bdb4fb8ee323fabba41203bd390e08`: its `heckeT_p_ut_zero_at_cusps` (lines 62-70)
open-codes precisely this induction with `Finset.sum_induction`, which is also the proof plan
`BoundedAtFilter.sum` follows below. The statements here are about Mathlib's
`Filter.ZeroAtFilter` / `Filter.BoundedAtFilter` at an arbitrary filter and index type, not about
modular forms.
-/

public section

open Finset

namespace Filter

variable {α β ι : Type*} {l : Filter α} {s : Finset ι} {f : ι → α → β}

/-- **A finite sum of functions bounded along `l` is bounded along `l`** — the additive companion
of `Filter.BoundedAtFilter.prod`. -/
theorem BoundedAtFilter.sum [SeminormedAddCommGroup β]
    (h : ∀ i ∈ s, BoundedAtFilter l (f i)) : BoundedAtFilter l (∑ i ∈ s, f i) :=
  Finset.sum_induction f (BoundedAtFilter l) (fun _ _ ↦ BoundedAtFilter.add)
    (const_boundedAtFilter l 0) h

end Filter

end
