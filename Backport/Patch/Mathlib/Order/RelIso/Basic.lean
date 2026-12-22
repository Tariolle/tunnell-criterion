/-
Copyright (c) 2017 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.Order.RelIso.Basic
public import Mathlib.Logic.Embedding.Basic
public import Mathlib.Order.RelClasses
public import Backport.Patch.Mathlib.Basic.Unique
public import Backport.Patch.Mathlib.Data.Subtype
public import Backport.Patch.Mathlib.Logic.Equiv.Prod

/- Declarations of `Mathlib.Order.RelIso.Basic` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


/-!
# Relation homomorphisms, embeddings, isomorphisms

This file defines relation homomorphisms, embeddings, isomorphisms and order embeddings and
isomorphisms.

## Main declarations

* `RelHom`: Relation homomorphism. A `RelHom r s` is a function `f : α → β` such that
  `r a b → s (f a) (f b)`.
* `RelEmbedding`: Relation embedding. A `RelEmbedding r s` is an embedding `f : α ↪ β` such that
  `r a b ↔ s (f a) (f b)`.
* `RelIso`: Relation isomorphism. A `RelIso r s` is an equivalence `f : α ≃ β` such that
  `r a b ↔ s (f a) (f b)`.
* `sumLexCongr`, `prodLexCongr`: Creates a relation homomorphism between two `Sum.Lex` or two
  `Prod.Lex` from relation homomorphisms between their arguments.

## Notation

* `→r`: `RelHom`
* `↪r`: `RelEmbedding`
* `≃r`: `RelIso`
-/

@[expose] public section

open Function

universe u v w

variable {α β γ δ : Type*} {r : α → α → Prop} {s : β → β → Prop}
  {t : γ → γ → Prop} {u : δ → δ → Prop}

section

export RelHomClass (map_rel)

end

namespace RelHomClass

variable {F : Type*} [FunLike F α β]

-- TODO? deprecate `wellFounded`, and rename `wellFounded'` to `wellFounded`.

end RelHomClass

namespace RelHom

end RelHom

namespace RelEmbedding

end RelEmbedding

namespace RelEmbedding

end RelEmbedding

namespace RelIso

-- `simps` crashes if asked to generate these

@[simp] lemma relEmbeddingCongr_refl : relEmbeddingCongr (.refl r) (.refl s) = .refl (r ↪r s) := rfl

@[simp]
lemma relEmbeddingCongr_trans_relEmbeddingCongr {α₁ β₁ α₂ β₂ α₃ β₃ : Type*}
    {r₁ : α₁ → α₁ → Prop} {s₁ : β₁ → β₁ → Prop} {r₂ : α₂ → α₂ → Prop} {s₂ : β₂ → β₂ → Prop}
    {r₃ : α₃ → α₃ → Prop} {s₃ : β₃ → β₃ → Prop}
    (e₁ : r₁ ≃r r₂) (e₂ : s₁ ≃r s₂) (e₁' : r₂ ≃r r₃) (e₂' : s₂ ≃r s₃) :
    (relEmbeddingCongr e₁ e₂).trans (relEmbeddingCongr e₁' e₂') =
      relEmbeddingCongr (e₁.trans e₁') (e₂.trans e₂') := rfl

@[simp] lemma relIsoCongr_refl : relIsoCongr (.refl r) (.refl s) = .refl (r ≃r s) := rfl

@[simp] lemma relIsoCongr_trans_relIsoCongr {α₁ β₁ α₂ β₂ α₃ β₃ : Type*}
    {r₁ : α₁ → α₁ → Prop} {s₁ : β₁ → β₁ → Prop} {r₂ : α₂ → α₂ → Prop} {s₂ : β₂ → β₂ → Prop}
    {r₃ : α₃ → α₃ → Prop} {s₃ : β₃ → β₃ → Prop}
    (e₁ : r₁ ≃r r₂) (e₂ : s₁ ≃r s₂) (e₁' : r₂ ≃r r₃) (e₂' : s₂ ≃r s₃) :
    (relIsoCongr e₁ e₂).trans (relIsoCongr e₁' e₂') =
      relIsoCongr (e₁.trans e₁') (e₂.trans e₂') := rfl

end RelIso
