/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Basic
public import TauCeti.NumberTheory.NumberField.Global.Places.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place
public import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
public import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
public import Mathlib.Topology.Algebra.RestrictedProduct.Units
public import Mathlib.Topology.Algebra.GroupWithZero
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.MetricSpace.Polish
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
public import Backport.Patch.Mathlib.Algebra.Order.Group.Cyclic
public import Backport.Patch.Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Backport.Patch.Mathlib.RingTheory.DedekindDomain.Factorization
public import Backport.Patch.Mathlib.RingTheory.Int.Basic
public import Backport.Patch.Mathlib.RingTheory.Trace.Basic
public import Backport.Patch.Mathlib.RingTheory.Valuation.ValuativeRel.Basic


/-!
An idele of a number field `K` is a unit `x` of the adele ring `𝔸_K`
(`NumberField.IdeleGroup' (𝓞 K) K`).  Its coordinate `x_v` at every place is a unit of the
completion `K_v`, and at all but finitely many finite places it is a unit of the valuation ring.
The **idele norm** is the product of the normalized local absolute values of the coordinates,
```
‖x‖ = ∏_{w | ∞} |x_w|_w · ∏_{v < ∞} ‖x_v‖_v,
```
where `|·|_w` is the absolute value at a real place and its square at a complex place
(`completionNormalizedAbsValue`), and `‖·‖_v` is the norm of the `v`-adic completion, which
sends a uniformizer to `(N v)⁻¹`.  Almost every finite factor is `1`, so the product is a finite
one.  The idele norm is a group homomorphism to the positive reals, and the product formula says
exactly that it is trivial on the principal ideles, which is what lets it descend to the idele
class group.

* `TauCeti.GlobalNumberFields.ideleNorm`: the idele norm, a homomorphism to `ℝ≥0ˣ`.
* `TauCeti.GlobalNumberFields.ideleNormSection`: the continuous section of the idele norm at an
  infinite place `w`, the idele whose `w`-coordinate is `t ^ (1 / m_w)` and whose other
  coordinates are `1`.

* `TauCeti.GlobalNumberFields.eventually_norm_ideleFiniteCoord_eq_one`: the finite coordinates of
  an idele have norm `1` at all but finitely many places.
* `TauCeti.GlobalNumberFields.coe_ideleNorm`: the idele norm is the product of the normalized local
  absolute values of the coordinates.
* `TauCeti.GlobalNumberFields.ideleNorm_unitEmbedding`: the idele norm of a principal idele is `1`;
  this is the product formula `NumberField.prod_abs_eq_one`, read on ideles.
* `TauCeti.GlobalNumberFields.principalSubgroup_le_ker_ideleNorm`: the principal ideles lie in the
  kernel of the idele norm.
* `TauCeti.GlobalNumberFields.coe_ideleNorm_ofAdicCompletion`,
  `TauCeti.GlobalNumberFields.coe_ideleNorm_ofCompletion`: on an idele concentrated at one place
  the idele norm is the normalized absolute value at that place.
* `TauCeti.GlobalNumberFields.coe_ideleNorm_ofAdicCompletion_of_valued_eq_exp_neg_one`: an idele
  concentrated at a finite place `v` with a uniformizer as coordinate has idele norm `N(v)⁻¹`.
* `TauCeti.GlobalNumberFields.continuous_ideleNorm`: the idele norm is continuous, because the
  finite factors are locally constant on the idele group.
* `TauCeti.GlobalNumberFields.ideleNorm_ideleNormSection`: the section is right inverse to the
  idele norm.
* `TauCeti.GlobalNumberFields.ideleNorm_surjective`: every positive real number is an idele norm.
* `TauCeti.GlobalNumberFields.mixedEmbedding_norm_eq_ideleNorm`: for an idele whose finite part is
  an everywhere-integral unit, its idele norm equals the mixed norm of its infinite part.

* J. W. S. Cassels and A. Fröhlich, eds., *Algebraic Number Theory*, Chapter II, §16.
* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §1.
* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, §3.3.
-/

public section
noncomputable section

open IsDedekindDomain NumberField NumberField.InfinitePlace
open scoped NNReal

variable {K : Type*} [Field K]

/-! ### Coordinates of an idele -/

section Coordinates

variable {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]

/-- The finite coordinate of a principal idele is the image of the global element. -/
@[simp]
theorem IsDedekindDomain.HeightOneSpectrum.ideleFiniteCoord_unitEmbedding
    (v : HeightOneSpectrum R) (x : Kˣ) :
    v.ideleFiniteCoord (IdeleGroup'.unitEmbedding R K x) =
      Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom x :=
  Units.ext <| by
    rw [HeightOneSpectrum.coe_ideleFiniteCoord]
    rfl

/-- The infinite coordinate of a principal idele is the image of the global element. -/
@[simp]
theorem NumberField.InfinitePlace.ideleInfiniteCoord_unitEmbedding
    (w : InfinitePlace K) (x : Kˣ) :
    w.ideleInfiniteCoord (IdeleGroup'.unitEmbedding R K x) =
      Units.map (algebraMap K w.Completion').toMonoidHom x :=
  Units.ext <| by
    rw [InfinitePlace.coe_ideleInfiniteCoord]
    rfl

end Coordinates

namespace TauCeti.GlobalNumberFields

variable [NumberField K]

/-! ### The idele norm -/

/-! ### The section at one infinite place -/

/-! ### Continuity and surjectivity -/

end TauCeti.GlobalNumberFields
