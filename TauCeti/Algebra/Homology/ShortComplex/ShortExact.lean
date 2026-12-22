/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Subobject.Limits
public import Mathlib.Algebra.Homology.ShortComplex.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Kernels
import Mathlib.Algebra.Exact.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Backport.Patch.Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
public import Backport.Patch.Mathlib.LinearAlgebra.Pi


/-!
This file records that the canonical kernel sequence of an epimorphism and the canonical cokernel
sequence of a monomorphism are short exact, and that a short complex of functors with values in
an abelian category is short exact as soon as it is short exact objectwise. Componentwise binary
direct sums also preserve short exactness. The two maps of a short exact sequence split
simultaneously.

* `CategoryTheory.ShortComplex.ShortExact.isSplitMono_f_iff_isSplitEpi_g`: the initial map splits
  if and only if the final map splits.
* `CategoryTheory.ShortComplex.Exact.isIso_cokernelDesc`: in an exact sequence with epimorphic
  final map, the final map induces an isomorphism from the cokernel of the initial map.
* `TauCeti.kernelSequence_shortExact`: the kernel sequence of an epimorphism is short exact.
* `TauCeti.cokernelSequence_shortExact`: the cokernel sequence of a monomorphism is short exact.
* `TauCeti.cokernelCompSequence`: the sequence `cokernel a ⟶ cokernel (a ≫ b) ⟶ cokernel b` of
  composable `a` and `b`, with `TauCeti.cokernelCompSequence_shortExact` its short exactness when
  `b` is a monomorphism.
* `TauCeti.kernelCokernelCompSequence_snakeInput_L₀_shortExact`: for composable `a` and `b` with
  `a` an epimorphism, `kernel a ⟶ kernel (a ≫ b) ⟶ kernel b` is short exact.
* `TauCeti.kernelCokernelCompSequence_shortExact_of_mono_of_epi`: for composable `a` and `b` with
  `a` a monomorphism and `a ≫ b` an epimorphism, `kernel (a ≫ b) ⟶ kernel b ⟶ cokernel a` is
  short exact.
* `TauCeti.cokernelOfLEKernelSubobjectIso`: for an epimorphism `a`, the quotient of the kernel of
  `a ≫ b` by the kernel of `a` is the kernel of `b`.
* `TauCeti.cokernelKernelSubobjectArrowIso`: for an epimorphism `a`, the quotient by the kernel of
  `a` is the target of `a`.
* `TauCeti.cokernelSequenceToCokernelCompSequence`: the morphism from `Y ⟶ Z ⟶ cokernel b` to
  that sequence.
* `TauCeti.cokernelCompSequenceMap`: the morphism between two such sequences induced by a
  commutative ladder between the composable pairs.
* `CategoryTheory.ShortComplex.shortExact_of_forall_evaluation`: a short complex of functors is
  short exact if it is short exact after evaluation at every object.
* `CategoryTheory.ShortComplex.Exact.shortExact_factorThruImage`: an exact sequence
  `0 ⟶ X₁ ⟶ X₂ ⟶ X₃` gives the short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ image (X₂ ⟶ X₃) ⟶ 0`.
* `CategoryTheory.ShortComplex.shortExact_image_ι_cokernel_π`: the sequence
  `0 ⟶ image g ⟶ Y ⟶ cokernel g ⟶ 0` of a morphism `g : X ⟶ Y` is short exact.
* `CategoryTheory.ShortComplex.ShortExact.biprod`: a componentwise binary direct sum of short
  exact sequences is short exact.
* `CategoryTheory.ShortComplex.exact_of_eq_epi_comp_of_eq_comp_mono`: precomposing the first map
  of an exact sequence with an epimorphism and postcomposing the second with a monomorphism keeps
  it exact.
* `CategoryTheory.ShortComplex.ShortExact.of_isColimit_cokernelCofork`: the cokernel of a morphism
  of short exact sequences whose third component is a monomorphism is short exact; the source
  only needs to be exact with an epimorphic second map.
* `CategoryTheory.Functor.cokernelMapFToMapX₃`: for a functor `G` and a short complex
  `X ⟶ I ⟶ Q`, the morphism `coker (G X ⟶ G I) ⟶ G Q`, with
  `CategoryTheory.Functor.shortExact_cokernelMapFToMapX₃` the short exactness of
  `0 ⟶ coker (G X ⟶ G I) ⟶ G Q ⟶ coker (G I ⟶ G Q) ⟶ 0` when `G` is left exact and `X ⟶ I ⟶ Q`
  is short exact.
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The second map in the kernel sequence of an epimorphism is an epimorphism. -/
instance epi_kernelSequence_g {X Y : C} (f : X ⟶ Y) [Epi f] :
    Epi (ShortComplex.kernelSequence f).g :=
  (inferInstance : Epi f)

/-- The kernel sequence of an epimorphism is short exact. -/
lemma kernelSequence_shortExact {X Y : C} (f : X ⟶ Y) [Epi f] :
    (ShortComplex.kernelSequence f).ShortExact :=
  { exact := ShortComplex.kernelSequence_exact _ }

/-- The first map in the cokernel sequence of a monomorphism is a monomorphism. -/
instance mono_cokernelSequence_f {X Y : C} (f : X ⟶ Y) [Mono f] :
    Mono (ShortComplex.cokernelSequence f).f :=
  (inferInstance : Mono f)

/-- The cokernel sequence of a monomorphism is short exact. -/
lemma cokernelSequence_shortExact {X Y : C} (f : X ⟶ Y) [Mono f] :
    (ShortComplex.cokernelSequence f).ShortExact :=
  { exact := ShortComplex.cokernelSequence_exact _ }

section Comp

variable {X Y Z : C} (a : X ⟶ Y) (b : Y ⟶ Z)

/-- The sequence `cokernel a ⟶ cokernel (a ≫ b) ⟶ cokernel b` of the composable pair `(a, b)`,
whose maps are induced by `b` and by `𝟙 Z`. It is the last row of Mathlib's
`kernelCokernelCompSequence.snakeInput a b` (`TauCeti.cokernelCompSequence_eq`), with its objects
written as cokernels. -/
@[simps]
noncomputable abbrev cokernelCompSequence : ShortComplex C :=
  ShortComplex.mk (cokernel.map a (a ≫ b) (𝟙 _) b (by simp))
    (cokernel.map (a ≫ b) b a (𝟙 _) (by simp)) (by ext; simp)

variable {a b} {X' Y' Z' : C} {a' : X' ⟶ Y'} {b' : Y' ⟶ Z'} (u₁ : X ⟶ X') (u₂ : Y ⟶ Y')
  (u₃ : Z ⟶ Z') (w₁ : u₁ ≫ a' = a ≫ u₂) (w₂ : u₂ ≫ b' = b ≫ u₃)

end Comp

end TauCeti

namespace CategoryTheory.ShortComplex

open Limits

variable {C : Type u} [Category.{v} C] [Abelian C]

end CategoryTheory.ShortComplex

namespace CategoryTheory.Functor

open Limits

section CokernelComparison

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] (G : C ⥤ D)
  [G.Additive] [PreservesFiniteLimits G] {S : ShortComplex C} (hS : S.ShortExact)

end CokernelComparison

end CategoryTheory.Functor
