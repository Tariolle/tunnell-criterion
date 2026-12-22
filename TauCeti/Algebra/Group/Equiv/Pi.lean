/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Logic.Equiv.Basic
public import Backport.Patch.Mathlib.Algebra.Group.Prod


/-!
Functions into products are multiplicatively (additively) equivalent to products of function
spaces: a family of pairs regroups into a pair of families. In the torsion decomposition of an
elliptic curve, each primary component of `E[N]` is a product of two cyclic groups; regrouping
lets the Chinese remainder theorem reassemble the first and second cyclic factors separately into
`ZMod N`.

Coordinate transport by `MulEquiv.arrowCongr` (`AddEquiv.arrowCongr`) inverts by reversing both
the coordinate and alphabet equivalences.

Transporting a product `∀ i, M i` of monoids along an equivalence `e : ι' ≃ ι` of the index types,
`MulEquiv.piCongrLeft M e : (∀ i', M (e i')) ≃* ∀ i, M i`, is `Equiv.piCongrLeft` as a
multiplicative equivalence; it relabels the factors of a product of groups. Relabelling along two
equivalences in turn is relabelling along their composite (`MulEquiv.piCongrLeft_trans`).

A product indexed by `Option α` splits off its factor at `none`:
`MulEquiv.piOptionEquivProd : (∀ a, N a) ≃* N none × ∀ a, N (some a)` is
`Equiv.piOptionEquivProd` as a multiplicative equivalence.

* `TauCeti.MulEquiv.arrowProdEquivProdArrow`:
  `(∀ i, M i × N i) ≃* (∀ i, M i) × (∀ i, N i)`, with additive version
  `TauCeti.AddEquiv.arrowProdEquivProdArrow`.
* `MulEquiv.arrowCongr_symm`, `AddEquiv.arrowCongr_symm`: inversion reverses both equivalences
  in function transport.
* `MulEquiv.piCongrLeft`, `AddEquiv.piCongrLeft`: transport of dependent functions along an
  equivalence of the index types.
* `MulEquiv.piOptionEquivProd`, `AddEquiv.piOptionEquivProd`: splitting off the factor at `none`
  of a product indexed by `Option α`.
-/

public section

namespace MulEquiv

variable {ι ι' ι'' : Type*} (M : ι → Type*) [∀ i, Mul (M i)]

variable {α : Type*} {N : Option α → Type*} [∀ a, Mul (N a)]

end MulEquiv

namespace TauCeti.MulEquiv

variable {ι : Type*} (M N : ι → Type*) [∀ i, Mul (M i)] [∀ i, Mul (N i)]

/-- Functions into products are multiplicatively equivalent to products of function spaces. -/
@[to_additive _root_.TauCeti.AddEquiv.arrowProdEquivProdArrow
/-- Functions into products are additively equivalent to products of function spaces. -/]
def arrowProdEquivProdArrow : (∀ i, M i × N i) ≃* (∀ i, M i) × (∀ i, N i) :=
  { Equiv.arrowProdEquivProdArrow ι M N with map_mul' := fun _ _ ↦ rfl }

end TauCeti.MulEquiv
