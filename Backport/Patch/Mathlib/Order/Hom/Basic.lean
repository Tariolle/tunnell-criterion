/-
Copyright (c) 2020 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.Disjoint
public import Mathlib.Order.RelIso.Basic
public import Mathlib.Tactic.Monotonicity.Attr
public import Backport.Patch.Mathlib.Basic.Unique
public import Backport.Patch.Mathlib.Data.Subtype
public import Backport.Patch.Mathlib.Logic.Equiv.Prod
public import Backport.Patch.Mathlib.Order.RelIso.Basic

/- Declarations of `Mathlib.Order.Hom.Basic` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


/-!
# Order homomorphisms

This file defines order homomorphisms, which are bundled monotone functions. A preorder
homomorphism `f : α →o β` is a function `α → β` along with a proof that `∀ x y, x ≤ y → f x ≤ f y`.

## Main definitions

In this file we define the following bundled monotone maps:
* `OrderHom α β` a.k.a. `α →o β`: Preorder homomorphism.
  An `OrderHom α β` is a function `f : α → β` such that `a₁ ≤ a₂ → f a₁ ≤ f a₂`
* `OrderEmbedding α β` a.k.a. `α ↪o β`: Relation embedding.
  An `OrderEmbedding α β` is an embedding `f : α ↪ β` such that `a ≤ b ↔ f a ≤ f b`.
  Defined as an abbreviation of `@RelEmbedding α β (≤) (≤)`.
* `OrderIso`: Relation isomorphism.
  An `OrderIso α β` is an equivalence `f : α ≃ β` such that `a ≤ b ↔ f a ≤ f b`.
  Defined as an abbreviation of `@RelIso α β (≤) (≤)`.

We also define many `OrderHom`s. In some cases we define two versions, one with `ₘ` suffix and
one without it (e.g., `OrderHom.compₘ` and `OrderHom.comp`). This means that the former
function is a "more bundled" version of the latter. We can't just drop the "less bundled" version
because the more bundled version usually does not work with dot notation.

* `OrderHom.id`: identity map as `α →o α`;
* `OrderHom.curry`: an order isomorphism between `α × β →o γ` and `α →o β →o γ`;
* `OrderHom.comp`: composition of two bundled monotone maps;
* `OrderHom.compₘ`: composition of bundled monotone maps as a bundled monotone map;
* `OrderHom.const`: constant function as a bundled monotone map;
* `OrderHom.prod`: combine `α →o β` and `α →o γ` into `α →o β × γ`;
* `OrderHom.prodₘ`: a more bundled version of `OrderHom.prod`;
* `OrderHom.prodIso`: order isomorphism between `α →o β × γ` and `(α →o β) × (α →o γ)`;
* `OrderHom.diag`: diagonal embedding of `α` into `α × α` as a bundled monotone map;
* `OrderHom.onDiag`: restrict a monotone map `α →o α →o β` to the diagonal;
* `OrderHom.fst`: projection `Prod.fst : α × β → α` as a bundled monotone map;
* `OrderHom.snd`: projection `Prod.snd : α × β → β` as a bundled monotone map;
* `OrderHom.prodMap`: `Prod.map f g` as a bundled monotone map;
* `Pi.evalOrderHom`: evaluation of a function at a point `Function.eval i` as a bundled
  monotone map;
* `OrderHom.coeFnHom`: coercion to function as a bundled monotone map;
* `OrderHom.apply`: application of an `OrderHom` at a point as a bundled monotone map;
* `OrderHom.pi`: combine a family of monotone maps `f i : α →o π i` into a monotone map
  `α →o Π i, π i`;
* `OrderHom.piIso`: order isomorphism between `α →o Π i, π i` and `Π i, α →o π i`;
* `OrderHom.subtype.val`: embedding `Subtype.val : Subtype p → α` as a bundled monotone map;
* `OrderHom.dual`: reinterpret a monotone map `α →o β` as a monotone map `αᵒᵈ →o βᵒᵈ`;
* `OrderHom.dualIso`: order isomorphism between `α →o β` and `(αᵒᵈ →o βᵒᵈ)ᵒᵈ`;
* `OrderHom.compl`: order isomorphism `α ≃o αᵒᵈ` given by taking complements in a
  Boolean algebra;

We also define two functions to convert other bundled maps to `α →o β`:

* `OrderEmbedding.toOrderHom`: convert `α ↪o β` to `α →o β`;
* `RelHom.toOrderHom`: convert a `RelHom` between strict orders to an `OrderHom`.

## Tags

monotone map, bundled morphism
-/

@[expose] public section

-- Developments relating order homs and sets belong in `Order.Hom.Set` or later.
open OrderDual

variable {F α β γ δ : Type*}



-- These instances are here just to make `to_dual` work correctly


export OrderIsoClass (map_le_map_iff)

-- See note [lower instance priority]

namespace OrderHomClass

variable [Preorder α] [Preorder β] [FunLike F α β] [OrderHomClass F α β]

end OrderHomClass

section OrderIsoClass

section LE

variable [LE α] [LE β] [EquivLike F α β] [OrderIsoClass F α β]

end LE

variable [Preorder α] [Preorder β] [EquivLike F α β] [OrderIsoClass F α β]

end OrderIsoClass

namespace OrderHom

variable [Preorder α] [Preorder β] [Preorder γ] [Preorder δ]

/- TODO: all other DFunLike classes use `apply` instead of `coe`
for the projection names. Maybe we should change this. -/

-- See library note [partially-applied ext lemmas]

variable {ι : Type*} {π : ι → Type*} [∀ i, Preorder (π i)]

end OrderHom

namespace OrderEmbedding

section LE

variable [LE α] [LE β] [LE γ] [LE δ]

end LE

section Preorder

variable [Preorder α] [Preorder β] (f : α ↪o β)

end Preorder

end OrderEmbedding

section Disjoint

variable [PartialOrder α] [PartialOrder β] (f : OrderEmbedding α β)

end Disjoint

section RelHom

variable [PartialOrder α] [Preorder β]

namespace RelHom

variable (f : ((· < ·) : α → α → Prop) →r ((· < ·) : β → β → Prop))

end RelHom

end RelHom

namespace OrderIso

section LE

variable [LE α] [LE β] [LE γ] [LE δ]

-- See note [partially-applied ext lemmas]

@[simp]
theorem toEquiv_trans (e : α ≃o β) (e' : β ≃o γ) :
    (e.trans e').toEquiv = e.toEquiv.trans e'.toEquiv :=
  rfl

@[simp] lemma arrowCongr_refl {α β : Type*} [Preorder α] [Preorder β] :
    arrowCongr (.refl α) (.refl β) = .refl (α →o β) := rfl

@[simp] lemma arrowCongr_trans {α₁ α₂ α₃ β₁ β₂ β₃ : Type*} [Preorder α₁] [Preorder α₂]
    [Preorder α₃] [Preorder β₁] [Preorder β₂] [Preorder β₃]
    (e₁ : α₁ ≃o α₂) (e₁' : β₁ ≃o β₂) (e₂ : α₂ ≃o α₃) (e₂' : β₂ ≃o β₃) :
    arrowCongr (e₁.trans e₂) (e₁'.trans e₂') = (arrowCongr e₁ e₁').trans (arrowCongr e₂ e₂') := rfl

@[simp, grind =] lemma symm_arrowCongr {α₁ α₂ β₁ β₂ : Type*} [Preorder α₁] [Preorder α₂]
    [Preorder β₁] [Preorder β₂] (e₁ : α₁ ≃o α₂) (e₂ : β₁ ≃o β₂) :
    (arrowCongr e₁ e₂).symm = arrowCongr e₁.symm e₂.symm := rfl

@[simp] lemma conj_refl {α : Type*} [Preorder α] : conj (.refl α) = Equiv.refl (α →o α) := rfl

@[simp]
lemma conj_trans_conj {α β γ} [Preorder α] [Preorder β] [Preorder γ] (e₁ : α ≃o β) (e₂ : β ≃o γ) :
    e₁.conj.trans e₂.conj = (e₁.trans e₂).conj := rfl

@[simp, grind =]
lemma symm_orderEmbeddingCongr (f : α ≃o γ) (g : β ≃o δ) :
    (orderEmbeddingCongr f g).symm = orderEmbeddingCongr f.symm g.symm := rfl

@[simp]
lemma orderEmbeddingCongr_refl :
    orderEmbeddingCongr (.refl α) (.refl β) = Equiv.refl (α ↪o β) := rfl

-- We want this lemma to have higher priority than
-- `RelIso.relEmbeddingCongr_trans_relEmbeddingCongr`
@[simp high]
lemma orderEmbeddingCongr_trans {ε ζ : Type*} [LE ε] [LE ζ]
    (f : α ≃o γ) (g : β ≃o δ) (f' : γ ≃o ε) (g' : δ ≃o ζ) :
    (orderEmbeddingCongr f g).trans (orderEmbeddingCongr f' g') =
      orderEmbeddingCongr (f.trans f') (g.trans g') := rfl

-- We want this lemma to have higher priority than `RelIso.relIsoCongr_apply`

@[simp, grind =]
lemma symm_orderIsoCongr (f : α ≃o γ) (g : β ≃o δ) :
    (orderIsoCongr f g).symm = orderIsoCongr f.symm g.symm := rfl

@[simp] lemma orderIsoCongr_refl : orderIsoCongr (.refl α) (.refl β) = .refl (α ≃o β) := rfl

-- We want this lemma to have higher priority than `RelIso.relIsoCongr_trans_relIsoCongr`
@[simp high]
lemma orderIsoCongr_trans_orderIsoCongr {ε ζ : Type*} [LE ε] [LE ζ]
    (e₁ : α ≃o γ) (e₂ : β ≃o δ) (e₁' : γ ≃o ε) (e₂' : δ ≃o ζ) :
    (orderIsoCongr e₁ e₂).trans (orderIsoCongr e₁' e₂') =
      orderIsoCongr (e₁.trans e₁') (e₂.trans e₂') := rfl

@[simp]
theorem prodComm_trans_prodComm : (prodComm : α × β ≃o β × α).trans prodComm = .refl _ := rfl

variable (α)

variable {α}

end LE

section LE

variable [LE α] [LE β]

end LE

section Unique
variable {α β : Type*} [LE α] [Preorder β] [Unique β]

end Unique

variable [Preorder α] [Preorder β]

end OrderIso

namespace Equiv

variable [Preorder α] [Preorder β]

end Equiv

namespace StrictMono

variable [LinearOrder α] [Preorder β]
variable (f : α → β) (h_mono : StrictMono f)

end StrictMono

section
variable [LE α] [LE β] (f : α ≃o β)

@[simp] lemma OrderIso.dual_refl (α : Type*) [LE α] : (OrderIso.refl α).dual = .refl αᵒᵈ := rfl

@[simp] lemma OrderIso.dual_trans {γ : Type*} [LE γ] (g : β ≃o γ) :
    (f.trans g).dual = f.dual.trans g.dual := rfl

end

section LatticeIsos

section BoundedOrder

variable [Lattice α] [Lattice β] [BoundedOrder α] [BoundedOrder β] (f : α ≃o β)

end BoundedOrder

end LatticeIsos

