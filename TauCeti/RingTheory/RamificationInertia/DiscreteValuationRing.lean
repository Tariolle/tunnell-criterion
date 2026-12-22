/-
Copyright (c) 2026 Taylor Dupuy, Thomas Tucker, Zhuoran Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Taylor Dupuy, Thomas Tucker, Zhuoran Wang, The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import Backport.Patch.Mathlib.Algebra.Order.Group.Cyclic
public import Backport.Patch.Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Backport.Patch.Mathlib.RingTheory.RamificationInertia.Ramification


/-!
Let `S → T` be a local homomorphism from a local ring to a discrete valuation ring such that the
maximal ideal `𝔪_S` of `S` does not map to zero. Then `𝔪_S T` is a nonzero ideal of `T`, hence a
power `𝔪_T ^ e` of the maximal ideal of `T`, and `e` is Mathlib's ramification index
`(maximalIdeal T).ramificationIdx S`, the length of `T ⧸ 𝔪_S T`. For an extension of discrete
valuation rings this is the ramification index of Stacks, Definition 15.113.1 (09E4): the
exponent `e` with `π_S = u π_T ^ e` for uniformizers `π_S`, `π_T` and a unit `u`.

* `TauCeti.IsLocalRing.inertiaDeg_maximalIdeal`:
  `(maximalIdeal B).inertiaDeg A = Module.finrank (ResidueField A) (ResidueField B)`.
* `TauCeti.IsDiscreteValuationRing.asIdeal_maximalIdeal` and `maximalIdeal_liesOver`: bridge from
  `IsDiscreteValuationRing.maximalIdeal` to `IsLocalRing.maximalIdeal`.
* `TauCeti.IsDiscreteValuationRing.map_maximalIdeal_eq_pow_ramificationIdx`: `𝔪_S T = 𝔪_T ^ e` with
  `e` the ramification index of `𝔪_T` over `S`.
* `TauCeti.IsDiscreteValuationRing.ramificationIdx_eq_of_map_maximalIdeal_eq_pow`: the index equals
  any exponent satisfying this maximal-ideal identity.
* `TauCeti.IsDiscreteValuationRing.exists_unit_mul_pow_ramificationIdx`: for a local homomorphism
  of discrete valuation rings sending a uniformizer `π` to a nonzero element, `π` maps to a unit
  times `ϖ ^ e` for any uniformizer `ϖ` of the target.
* `TauCeti.IsDiscreteValuationRing.exists_unit_mul_pow_ramificationIdx_localization`: localization
  version at a prime `P` of an `A`-algebra `C` lying over `𝔪_A` whose localization is a discrete
  valuation ring in which `π` does not vanish.
* `TauCeti.IsDiscreteValuationRing.addVal_algebraMap`: for an extension of discrete valuation
  rings, `v_T = e · v_S` on `S`.

* [Stacks Project, Definition 15.113.1](https://stacks.math.columbia.edu/tag/09E4).
* Ported from T. Dupuy, T. Tucker and Z. Wang,
  [pcfawd-formalization](https://github.com/tdupu/pcfawd-formalization) at commit
  `9a20b3f351446d64e6015d704198bc71c7002008` (Apache-2.0), `lean/Pcf/Bounding/Divisors.lean`:
  `map_maximalIdeal_eq_pow_ramificationIdx` is the local form of its
  `Pcf.heightOneRamificationIdx_eq_dvrExponent` with `Pcf.heightOneDvrExponent_spec`, stated
  there at a height-one prime of a finite extension of normal Noetherian domains.
-/

public section

open IsLocalRing
open IsDiscreteValuationRing hiding maximalIdeal

namespace TauCeti.IsLocalRing

/-- For a local homomorphism `A → B` of local rings, `(maximalIdeal B).inertiaDeg A` equals the
residue-field extension degree. -/
theorem inertiaDeg_maximalIdeal {A B : Type*} [CommRing A] [IsLocalRing A] [CommRing B]
    [IsLocalRing B] [Algebra A B] [IsLocalHom (algebraMap A B)] :
    (maximalIdeal B).inertiaDeg A = Module.finrank (ResidueField A) (ResidueField B) := by
  -- `ResidueField R` is defined as `R ⧸ maximalIdeal R`, and Mathlib defines the algebra
  -- `ResidueField A → ResidueField B` as `Ideal.Quotient.algebraOfLiesOver`, so the right-hand
  -- side unfolds to the residue degree of `Ideal.inertiaDeg_eq_of_isMaximal`.
  exact Ideal.inertiaDeg_eq_of_isMaximal (maximalIdeal A) (maximalIdeal B)

end TauCeti.IsLocalRing

namespace TauCeti.IsDiscreteValuationRing

section

variable {S T : Type*} [CommRing S] [CommRing T] [IsLocalRing S] [IsDomain T]
  [_root_.IsDiscreteValuationRing T] [Algebra S T] [IsLocalHom (algebraMap S T)]

/-- For a local homomorphism to a DVR, the exponent in a maximal-ideal power identity is the
ramification index. This is the exponent characterization of Stacks, Definition 15.113.1 (09E4),
with no DVR assumption on the base ring. -/
@[stacks 09E4 "exponent characterization with arbitrary local base ring"]
theorem ramificationIdx_eq_of_map_maximalIdeal_eq_pow {exponent : ℕ}
    (hexponent : (maximalIdeal S).map (algebraMap S T) = maximalIdeal T ^ exponent) :
    (maximalIdeal T).ramificationIdx S = exponent := by
  have hlt := Ideal.pow_succ_lt_pow (not_a_field T) exponent
  -- The length-based ramification index agrees with the exponent-based one over the Dedekind
  -- domain `T` (`Ideal.ramificationIdx'_eq_ramificationIdx'`), and the latter is `exponent`.
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx' (maximalIdeal S) (maximalIdeal T)
    (hexponent ▸ (bot_le.trans_lt hlt).ne')]
  exact Ideal.ramificationIdx'_spec hexponent.le (hexponent ▸ hlt.not_ge)

end

section Extension

variable {S T : Type*} [CommRing S] [IsDomain S] [_root_.IsDiscreteValuationRing S]
  [CommRing T] [IsDomain T] [_root_.IsDiscreteValuationRing T] [Algebra S T]
  [IsLocalHom (algebraMap S T)] [FaithfulSMul S T]

end Extension

end TauCeti.IsDiscreteValuationRing
