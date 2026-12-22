/-
Copyright (c) 2023 Yuma Mizuno. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuma Mizuno

This file was modified: it is an excerpt of the Mathlib file of the same name at 31ce06ea,
adapted to Mathlib d13f23b7.
-/
module

public import Mathlib.CategoryTheory.Bicategory.Extension
public import Mathlib.CategoryTheory.Bicategory.Basic
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Backport.Patch.Mathlib.Basic.Unique
public import Backport.Patch.Mathlib.CategoryTheory.Category.Preorder
public import Backport.Patch.Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Backport.Patch.Mathlib.Data.Subtype
public import Backport.Patch.Mathlib.Logic.Equiv.Prod
public import Backport.Patch.Mathlib.Logic.Equiv.Set
public import Backport.Patch.Mathlib.Order.Hom.Basic
public import Backport.Patch.Mathlib.Order.RelIso.Basic

/- Declarations of `Mathlib.CategoryTheory.Bicategory.Extension` at Mathlib 31ce06ea that Mathlib d13f23b7 lacks,
backported for the Tunnell port. -/


/-!
# Extensions and lifts in bicategories

We introduce the concept of extensions and lifts within the bicategorical framework. These concepts
are defined by commutative diagrams in the (1-)categorical context. Within the bicategorical
framework, commutative diagrams are replaced by 2-morphisms. Depending on the orientation of the
2-morphisms, we define both left and right extensions (likewise for lifts). The use of left and
right here is a common one in the theory of Kan extensions.

## Implementation notes
We define extensions and lifts as objects in certain comma categories (`StructuredArrow` for left,
and `CostructuredArrow` for right). See the file `CategoryTheory.StructuredArrow` for properties
about these categories. We introduce some intuitive aliases. For example, `LeftExtension.extension`
is an alias for `Comma.right`.

## References
* https://ncatlab.org/nlab/show/lifts+and+extensions
* https://ncatlab.org/nlab/show/Kan+extension
-/

@[expose] public section

namespace CategoryTheory

namespace Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b c : B}

namespace LeftExtension

variable {f : a ⟶ b} {g : a ⟶ c}

variable {s t : LeftExtension f g}

@[simp]
theorem homMk_right (η : s.extension ⟶ t.extension) (w : s.unit ≫ f ◁ η = t.unit) :
    (homMk η w).right = η :=
  rfl

section OfIso

variable {f f' : a ⟶ b} (ef : f ≅ f') {g g' : a ⟶ c} (eg : g ≅ g')

end OfIso

section Paste

variable {d : B} {f : a ⟶ b} {g : a ⟶ c} {h : b ⟶ d}

variable {t : LeftExtension f g} {s : LeftExtension h t.extension}

end Paste

end LeftExtension

namespace LeftLift

variable {f : b ⟶ a} {g : c ⟶ a}

variable {s t : LeftLift f g}

@[simp]
theorem homMk_right (η : s.lift ⟶ t.lift) (w : s.unit ≫ η ▷ f = t.unit) :
    (homMk η w).right = η :=
  rfl

section OfIso

variable {f f' : b ⟶ a} (ef : f ≅ f') {g g' : c ⟶ a} (eg : g ≅ g')

end OfIso

section Paste

variable {d : B} {f : b ⟶ a} {g : d ⟶ a} {h : c ⟶ b}

variable {t : LeftLift f g} {s : LeftLift h t.lift}

end Paste

end LeftLift

namespace RightExtension

variable {f : a ⟶ b} {g : a ⟶ c}

variable {s t : RightExtension f g}

@[simp]
theorem homMk_left (η : s.extension ⟶ t.extension) (w : f ◁ η ≫ t.counit = s.counit) :
    (homMk η w).left = η :=
  rfl

section OfIso

variable {f f' : a ⟶ b} (ef : f ≅ f') {g g' : a ⟶ c} (eg : g ≅ g')

end OfIso

section Paste

variable {d : B} {f : a ⟶ b} {g : a ⟶ c} {h : b ⟶ d}

variable {t : RightExtension f g} {s : RightExtension h t.extension}

end Paste

end RightExtension

namespace RightLift

variable {f : b ⟶ a} {g : c ⟶ a}

variable {s t : RightLift f g}

@[simp]
theorem homMk_left (η : s.lift ⟶ t.lift) (w : η ▷ f ≫ t.counit = s.counit) :
    (homMk η w).left = η :=
  rfl

section OfIso

variable {f f' : b ⟶ a} (ef : f ≅ f') {g g' : c ⟶ a} (eg : g ≅ g')

end OfIso

section Paste

variable {d : B} {f : b ⟶ a} {g : d ⟶ a} {h : c ⟶ b}

variable {t : RightLift f g} {s : RightLift h t.lift}

end Paste

end RightLift

end Bicategory

end CategoryTheory
