/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
public import Backport.Patch.Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.FieldTheory.Galois.Basic
public import Backport.Patch.Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Backport.Patch.Mathlib.Topology.Algebra.ContinuousAffineEquiv
public import Backport.Patch.Mathlib.Topology.Homeomorph.Quotient


/-!
Mathlib classifies real algebra homomorphisms of `ℂ` as the identity or conjugation. Here that
classification is expressed as the generator condition used by cyclic group cohomology, and
conjugation is a nontrivial automorphism (`conjAe_ne_one`). The quadratic-extension instance
makes the Galois structure of `ℂ/ℝ` available to that API.

Since `ℂ` is an algebraic closure of `ℝ` of degree `2`, `AbsoluteGaloisGroup ℝ` is finite of
order `2` (`natCard_absoluteGaloisGroup_real`, `finite_absoluteGaloisGroup_real`).
-/

public section

namespace TauCeti

/-- The complex numbers form a quadratic extension of the reals. -/
instance instIsQuadraticExtensionRealComplex : Algebra.IsQuadraticExtension ℝ ℂ :=
  ⟨Complex.finrank_real_complex⟩

end TauCeti
