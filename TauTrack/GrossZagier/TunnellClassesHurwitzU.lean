
import TauTrack.GrossZagier.TunnellClassesHurwitz
import TauTrack.GrossZagier.TunnellClassesGenus

set_option maxHeartbeats 1600000


/-!
For `m ≡ 1 (mod 4)` the vectors `α = (a₁, a₂, a₃)` of norm `2m` have exactly one even
coordinate, divisible by `4`; those with `a₃` even and `a₁ ≡ a₂ (mod 4)` are
`y(i+j) + 2b(i−j) + 2c k`, the embeddings of `ℤ[√−2m]` into `U = ℤ[i+j] + 4𝒪_H` (`embU (2m)`).
For two of them the lattice `{b ∈ 𝒪_H : αb − bβ ∈ P⁵}` (`Glue`) depends only on
`(y mod 4, b mod 2, c mod 4)` of both; it is one of four lattices of index `16`, with Gram
matrix `gramU` when the types `c mod 4` agree and `gramUJ` otherwise (`classU_fin`, a finite
check; `ncard_commSet_U`).

Summing over all pairs (rotation by `ω`, a factor `9`; conjugation by `i`, a factor `4`):

* `hurwitzCount_U : hurwitzCount (2m) k = 18 · sturmU (N₀, N₂; k)` for `k < 9`;
* `HurwitzCountU m` : `hurwitzCount (2m) k = 576 · genusSumU m k` for `k < 9`, the count (H) in
  the maximal order;
* `genusCountU_of_hurwitzCountU : HurwitzCountU m → GenusCountU m`.
-/

open Quaternion Matrix

namespace TauTrack.GrossZagier.TunnellClasses

open TauTrack.GrossZagier TauTrack.GrossZagier.TunnellQuaternions
  TauTrack.S73.HurwitzEmbeddings TauTrack.S73.HurwitzClassOne
  TauTrack.GrossZagier.GrossHeightTunnell

/-! ## The four lattices -/

/-- Bases (columns, in `hurB`-coordinates) of the four lattices `{b : αb − bβ ∈ P⁵}`. -/
def matU : ℕ → Matrix (Fin 4) (Fin 4) ℤ
  | 0 => !![-1, 0, 0, -2; 0, -1, -2, -2; 0, -1, 2, -2; 0, 0, 0, 4]
  | 1 => !![0, -1, -2, -2; -1, -1, 0, -2; -1, 1, 0, -2; 0, 0, 0, 4]
  | 2 => !![0, -1, -2, -2; -1, -2, -2, 0; 1, -2, -2, 0; 0, 2, 4, 0]
  | _ => !![-1, 0, 0, -2; -1, -1, -2, 0; -1, 1, -2, 0; 2, 0, 0, 0]

/-- `4·(matU k)⁻¹`. -/
def invU : ℕ → Matrix (Fin 4) (Fin 4) ℤ
  | 0 => !![-4, 0, 0, -2; 0, -2, -2, -2; 0, -1, 1, 0; 0, 0, 0, 1]
  | 1 => !![0, -2, -2, -2; 0, -2, 2, 0; -2, 1, -1, -1; 0, 0, 0, 1]
  | 2 => !![0, -2, 2, 0; 0, -2, -2, -2; 0, 1, 1, 2; -2, 0, 0, -1]
  | _ => !![0, 0, 0, 2; 0, -2, 2, 0; 0, -1, -1, -1; -2, 0, 0, -1]

/-- The lattice of a pair of residue classes, `8·code + code'`; `0` at incompatible pairs. -/
def tabU : List ℕ :=
  [0, 1, 0, 0, 3, 2, 0, 0, 1, 0, 0, 0, 2, 3, 0, 0, 0, 0, 0, 1, 0, 0, 3, 2, 0, 0, 1, 0, 0, 0, 2,
  3, 3, 2, 0, 0, 0, 1, 0, 0, 2, 3, 0, 0, 1, 0, 0, 0, 0, 0, 3, 2, 0, 0, 0, 1, 0, 0, 2, 3, 0, 0,
  1, 0]

/-- The code of a residue class `(y mod 4, b mod 2, c mod 4)`, `y` odd and `c` even. -/
def codeU (y b c : ℤ) : ℕ := Int.toNat (y / 2 * 4 + 2 * b + c / 2)

/-- The lattice of a pair of residue classes. -/
def idxU (y b c y' b' c' : ℤ) : ℕ := tabU.getD (8 * codeU y b c + codeU y' b' c') 0

/-- The Gram matrix of the lattice `k`: `0` for `gramU`, `1` for `gramUJ`. -/
def gtU (k : ℕ) : ℕ := [0, 1, 1, 0].getD k 0

/-- **The classification modulo `P⁵` and `4𝒪`** (a finite check). -/
theorem classU_fin :
    ∀ y ∈ ([1, 3] : List ℤ), ∀ b ∈ ([0, 1] : List ℤ), ∀ c ∈ ([0, 2] : List ℤ),
    ∀ y' ∈ ([1, 3] : List ℤ), ∀ c' ∈ ([0, 2] : List ℤ),
        idxU y b c y' b c' < 4 ∧
        gtU (idxU y b c y' b c') = (if c = c' then 0 else 1) ∧
        ∀ w0 ∈ ([0, 1, 2, 3] : List ℤ), ∀ w1 ∈ ([0, 1, 2, 3] : List ℤ),
        ∀ w2 ∈ ([0, 1, 2, 3] : List ℤ), ∀ w3 ∈ ([0, 1, 2, 3] : List ℤ),
          (Glue (y + 2 * b) (y - 2 * b) (2 * c) (y' + 2 * b) (y' - 2 * b) (2 * c') w0 w1 w2 w3 ↔
            lat (invU (idxU y b c y' b c')) w0 w1 w2 w3) := by
  decide +kernel

private theorem mem_list4' (t : ℤ) : t % 4 ∈ ([0, 1, 2, 3] : List ℤ) := by
  have h : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  simpa using h

/-- **`Glue` for the class `U` is one of the four lattices**, determined by the residues. -/
theorem glueU_iff {y b c y' c' : ℤ} (hy : y ∈ ([1, 3] : List ℤ)) (hb : b ∈ ([0, 1] : List ℤ))
    (hc : c ∈ ([0, 2] : List ℤ)) (hy' : y' ∈ ([1, 3] : List ℤ)) (hc' : c' ∈ ([0, 2] : List ℤ))
    (qy qb qc qy' qb' qc' : ℤ) (w : Fin 4 → ℤ) :
    Glue (y + 4 * qy + 2 * (b + 2 * qb)) (y + 4 * qy - 2 * (b + 2 * qb)) (2 * (c + 4 * qc))
        (y' + 4 * qy' + 2 * (b + 2 * qb')) (y' + 4 * qy' - 2 * (b + 2 * qb')) (2 * (c' + 4 * qc'))
        (w 0) (w 1) (w 2) (w 3) ↔
      lat (invU (idxU y b c y' b c')) (w 0) (w 1) (w 2) (w 3) := by
  have e1 : y + 4 * qy + 2 * (b + 2 * qb) = (y + 2 * b) + 4 * (qy + qb) := by ring
  have e2 : y + 4 * qy - 2 * (b + 2 * qb) = (y - 2 * b) + 4 * (qy - qb) := by ring
  have e3 : 2 * (c + 4 * qc) = 2 * c + 4 * (2 * qc) := by ring
  have e1' : y' + 4 * qy' + 2 * (b + 2 * qb') = (y' + 2 * b) + 4 * (qy' + qb') := by ring
  have e2' : y' + 4 * qy' - 2 * (b + 2 * qb') = (y' - 2 * b) + 4 * (qy' - qb') := by ring
  have e3' : 2 * (c' + 4 * qc') = 2 * c' + 4 * (2 * qc') := by ring
  rw [e1, e2, e3, e1', e2', e3',
    glue_shift_left _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨qy + qc, by ring⟩,
    glue_shift_right _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨qy' + qc', by ring⟩]
  have hw : ∀ i, w i = w i % 4 + 4 * (w i / 4) := fun i ↦ by omega
  obtain ⟨f1, hf1⟩ : ∃ f, y' = y + 2 * f := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy hy'
    exact ⟨(y' - y) / 2, by omega⟩
  have hf1' : y' + 2 * b = (y + 2 * b) + 2 * f1 := by rw [hf1]; ring
  have hf2 : y' - 2 * b = (y - 2 * b) + 2 * f1 := by rw [hf1]; ring
  have hf3 : 2 * c' = 2 * c + 2 * (c' - c) := by ring
  have key := glue_shift_w (y + 2 * b) (y - 2 * b) (2 * c) f1 f1 (c' - c)
    (w 0 % 4) (w 1 % 4) (w 2 % 4) (w 3 % 4) (w 0 / 4) (w 1 / 4) (w 2 / 4) (w 3 / 4)
  rw [← hf1', ← hf2, ← hf3, ← hw 0, ← hw 1, ← hw 2, ← hw 3] at key
  have key2 := lat_shift (invU (idxU y b c y' b c')) (w 0 % 4) (w 1 % 4) (w 2 % 4) (w 3 % 4)
    (w 0 / 4) (w 1 / 4) (w 2 / 4) (w 3 / 4)
  rw [← hw 0, ← hw 1, ← hw 2, ← hw 3] at key2
  rw [key, key2]
  exact (classU_fin y hy b hb c hc y' hy' c' hc').2.2 _ (mem_list4' _) _ (mem_list4' _) _
    (mem_list4' _) _ (mem_list4' _)

/-- The shells of the Gram matrices `gramU`, `gramUJ`. -/
def shellsOfU : ℕ → List ℕ
  | 0 => shellsU
  | _ => shellsUJ

theorem shell_latU (k : ℕ) (hk : k < 4) (m : ℕ) (hm : m < 9) :
    {b : B2 | (∃ w : Fin 4 → ℤ, b = ofCoord hurB w ∧ ∀ i, (4 : ℤ) ∣ (invU k *ᵥ w) i) ∧
        nrd b = m}.ncard = (shellsOfU (gtU k)).getD m 0 := by
  interval_cases k
  · exact (shell_lattice gramU.G gramU.symm (matU 0) (invU 0) (by decide) (by decide)
      (by decide) m).trans (shells_gramU m hm)
  · exact (shell_lattice gramUJ.G gramUJ.symm (matU 1) (invU 1) (by decide) (by decide)
      (by decide) m).trans (shells_gramUJ m hm)
  · exact (shell_lattice gramUJ.G gramUJ.symm (matU 2) (invU 2) (by decide) (by decide)
      (by decide) m).trans (shells_gramUJ m hm)
  · exact (shell_lattice gramU.G gramU.symm (matU 3) (invU 3) (by decide) (by decide)
      (by decide) m).trans (shells_gramU m hm)

/-- **The count for one pair of embeddings into `U`.** -/
theorem ncard_commSet_U {y b c y' c' : ℤ} (hy : y ∈ ([1, 3] : List ℤ))
    (hb : b ∈ ([0, 1] : List ℤ)) (hc : c ∈ ([0, 2] : List ℤ)) (hy' : y' ∈ ([1, 3] : List ℤ))
    (hc' : c' ∈ ([0, 2] : List ℤ)) (qy qb qc qy' qb' qc' : ℤ) (m : ℕ) (hm : m < 9) :
    (commSet
      (pureQ (y + 4 * qy + 2 * (b + 2 * qb)) (y + 4 * qy - 2 * (b + 2 * qb)) (2 * (c + 4 * qc)))
      (pureQ (y' + 4 * qy' + 2 * (b + 2 * qb')) (y' + 4 * qy' - 2 * (b + 2 * qb'))
        (2 * (c' + 4 * qc'))) m).ncard =
      (shellsOfU (if c = c' then 0 else 1)).getD m 0 := by
  obtain ⟨hlt, hgt, -⟩ := classU_fin y hy b hb c hc y' hy' c' hc'
  rw [commSet_pureQ, ← hgt, ← shell_latU _ hlt m hm]
  congr 1
  ext b
  simp only [Set.mem_ofPred_eq, glueU_iff hy hb hc hy' hc', lat_iff_mulVec]

/-! ## The vectors `y(i+j) + 2b(i−j) + 2c k` and their types -/

/-- A sum invariant under the reflection `flipI` is twice the sum over the vectors satisfying
`Q`, when exactly one of `a`, `flipI a` satisfies `Q`. -/
theorem sum_flip (s : Finset (ℤ × ℤ × ℤ)) (hs : ∀ a, a ∈ s ↔ flipI a ∈ s)
    (Q : ℤ × ℤ × ℤ → Prop) [DecidablePred Q]
    (hQ : ∀ a ∈ s, (if Q a then 1 else 0) + (if Q (flipI a) then 1 else 0) = (1 : ℕ))
    (g : ℤ × ℤ × ℤ → ℕ) (hg : ∀ a, g (flipI a) = g a) :
    ∑ a ∈ s, g a = 2 * ∑ a ∈ s.filter Q, g a := by
  have h1 : ∑ a ∈ s, g a = ∑ a ∈ s, ((if Q a then g a else 0) +
      (if Q (flipI a) then g (flipI a) else 0)) := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have h := hQ a ha
    rw [hg a]
    by_cases p1 : Q a <;> by_cases p2 : Q (flipI a) <;> simp [p1, p2] at h ⊢
  have h2 : ∑ a ∈ s, (if Q (flipI a) then g (flipI a) else 0) =
      ∑ a ∈ s, (if Q a then g a else 0) :=
    Finset.sum_equiv flipI (fun a ↦ hs a) fun _ _ ↦ rfl
  rw [h1, Finset.sum_add_distrib, h2, Finset.sum_filter]
  ring

/-- The vectors of norm `N` with even third coordinate. -/
def vecU0 (N : ℕ) : Finset (ℤ × ℤ × ℤ) := (vec3 N).filter fun a ↦ a.2.2 % 2 = 0

/-- The vectors `y(i+j) + 2b(i−j) + 2c k` of norm `N`. -/
def vecU (N : ℕ) : Finset (ℤ × ℤ × ℤ) := (vecU0 N).filter fun a ↦ (a.1 - a.2.1) % 4 = 0

/-- The coordinate `y` on `i + j`. -/
def yU (a : ℤ × ℤ × ℤ) : ℤ := (a.1 + a.2.1) / 2

/-- The coordinate `b` on `2(i − j)`. -/
def bU (a : ℤ × ℤ × ℤ) : ℤ := (a.1 - a.2.1) / 4

/-- The coordinate `c` on `2k`. -/
def cU (a : ℤ × ℤ × ℤ) : ℤ := a.2.2 / 2

theorem vecU0_odd {m : ℕ} (hm : m % 4 = 1) {a : ℤ × ℤ × ℤ} (ha : a ∈ vecU0 (2 * m)) :
    a.1 % 2 = 1 ∧ a.2.1 % 2 = 1 ∧ a.2.2 % 4 = 0 := by
  rw [vecU0, Finset.mem_filter, mem_vec3] at ha
  obtain ⟨hnorm, hev⟩ := ha
  have h1 := sq_mod_eight a.1
  have h2 := sq_mod_eight a.2.1
  have h3 := sq_mod_eight a.2.2
  push_cast at hnorm
  have hm' : ((m : ℕ) : ℤ) % 4 = 1 := by omega
  omega

theorem vecU_param {m : ℕ} (hm : m % 4 = 1) {a : ℤ × ℤ × ℤ} (ha : a ∈ vecU (2 * m)) :
    yU a % 2 = 1 ∧ cU a % 2 = 0 ∧ a.1 = yU a + 2 * bU a ∧ a.2.1 = yU a - 2 * bU a ∧
      a.2.2 = 2 * cU a ∧ 2 * yU a ^ 2 + 8 * bU a ^ 2 + 4 * cU a ^ 2 = (2 * m : ℕ) ∧
      bU a % 2 = (m : ℤ) / 4 % 2 := by
  rw [vecU, Finset.mem_filter] at ha
  obtain ⟨ha0, hQ⟩ := ha
  obtain ⟨o1, o2, o3⟩ := vecU0_odd hm ha0
  rw [vecU0, Finset.mem_filter, mem_vec3] at ha0
  obtain ⟨hnorm, -⟩ := ha0
  obtain ⟨y, hy⟩ : ∃ y, y = yU a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = bU a := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = cU a := ⟨_, rfl⟩
  rw [← hy, ← hb, ← hc]
  unfold yU at hy
  unfold bU at hb
  unfold cU at hc
  have e1 : a.1 = y + 2 * b := by omega
  have e2 : a.2.1 = y - 2 * b := by omega
  have e3 : a.2.2 = 2 * c := by omega
  have en : 2 * y ^ 2 + 8 * b ^ 2 + 4 * c ^ 2 = (2 * m : ℕ) := by
    rw [← hnorm, e1, e2, e3]; ring
  have hyo : y % 2 = 1 := by omega
  have hce : c % 2 = 0 := by omega
  refine ⟨hyo, hce, e1, e2, e3, en, ?_⟩
  have h1 := sq_mod_eight y
  have h2 := sq_mod_two b
  have h3 := sq_mod_eight c
  push_cast at en
  omega

/-- The type of a vector of `vecU`: `c` modulo `4`. -/
def tauU (a : ℤ × ℤ × ℤ) : ℤ := cU a % 4

theorem tauU_mem {m : ℕ} (hm : m % 4 = 1) {a : ℤ × ℤ × ℤ} (ha : a ∈ vecU (2 * m)) :
    tauU a ∈ ({0, 2} : Finset ℤ) := by
  obtain ⟨-, hc, -⟩ := vecU_param hm ha
  have : tauU a = 0 ∨ tauU a = 2 := by unfold tauU; omega
  simpa using this

/-- **The count for a pair of vectors of `vecU`.** -/
theorem pairCount_U {m : ℕ} (hm : m % 4 = 1) {a c : ℤ × ℤ × ℤ} (ha : a ∈ vecU (2 * m))
    (hc : c ∈ vecU (2 * m)) (k : ℕ) (hk : k < 9) :
    pairCount k a c = (shellsOfU (if tauU a = tauU c then 0 else 1)).getD k 0 := by
  obtain ⟨ao, ae, a1, a2, a3, -, ab⟩ := vecU_param hm ha
  obtain ⟨co, ce, c1, c2, c3, -, cb⟩ := vecU_param hm hc
  have ea : pureQ a.1 a.2.1 a.2.2 = pureQ
      (yU a % 4 + 4 * (yU a / 4) + 2 * (bU a % 2 + 2 * (bU a / 2)))
      (yU a % 4 + 4 * (yU a / 4) - 2 * (bU a % 2 + 2 * (bU a / 2)))
      (2 * (cU a % 4 + 4 * (cU a / 4))) := by
    congr 1 <;> omega
  have ec : pureQ c.1 c.2.1 c.2.2 = pureQ
      (yU c % 4 + 4 * (yU c / 4) + 2 * (bU a % 2 + 2 * (bU c / 2)))
      (yU c % 4 + 4 * (yU c / 4) - 2 * (bU a % 2 + 2 * (bU c / 2)))
      (2 * (cU c % 4 + 4 * (cU c / 4))) := by
    congr 1 <;> omega
  have hy : ∀ t : ℤ, t % 2 = 1 → t % 4 ∈ ([1, 3] : List ℤ) := by
    intro t ht
    have : t % 4 = 1 ∨ t % 4 = 3 := by omega
    simpa using this
  have hb : ∀ t : ℤ, t % 2 ∈ ([0, 1] : List ℤ) := by
    intro t
    have : t % 2 = 0 ∨ t % 2 = 1 := by omega
    simpa using this
  have hcc : ∀ t : ℤ, t % 2 = 0 → t % 4 ∈ ([0, 2] : List ℤ) := by
    intro t ht
    have : t % 4 = 0 ∨ t % 4 = 2 := by omega
    simpa using this
  rw [pairCount, ea, ec]
  exact ncard_commSet_U (hy _ ao) (hb _) (hcc _ ae) (hy _ co) (hcc _ ce) _ _ _ _ _ _ k hk

/-- **The vectors of a given type are the embeddings of that type.** -/
theorem card_tauU {m : ℕ} (hm : m % 4 = 1) (r : ℤ) :
    ((vecU (2 * m)).filter fun a ↦ tauU a = r).card = (embUType (2 * m) r).ncard := by
  rw [← Set.ncard_coe_finset]
  have hn0 : 0 < 2 * m := by omega
  refine Set.ncard_congr (fun a _ ↦ ![-(2 * (2 * m : ℕ) : ℤ), yU a, bU a, cU a]) ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_coe, Finset.mem_filter] at ha
    obtain ⟨-, -, -, -, -, an, -⟩ := vecU_param hm ha.1
    exact ⟨(mem_embU_iff hn0 _).mpr ⟨by simp, by simpa using an⟩, by simpa [tauU] using ha.2⟩
  · intro a b ha hb h
    rw [Finset.mem_coe, Finset.mem_filter] at ha hb
    obtain ⟨-, -, a1, a2, a3, -, -⟩ := vecU_param hm ha.1
    obtain ⟨-, -, b1, b2, b3, -, -⟩ := vecU_param hm hb.1
    have e1 := congrFun h 1
    have e2 := congrFun h 2
    have e3 := congrFun h 3
    simp only [Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at e1 e2 e3
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [a1, b1, e1, e2]
    · rw [a2, b2, e1, e2]
    · rw [a3, b3, e3]
  · intro x hx
    obtain ⟨hemb, hx3⟩ := hx
    obtain ⟨h0, hnorm⟩ := (mem_embU_iff hn0 x).mp hemb
    have hy : yU (x 1 + 2 * x 2, x 1 - 2 * x 2, 2 * x 3) = x 1 := by
      simp only [yU]; omega
    have hb : bU (x 1 + 2 * x 2, x 1 - 2 * x 2, 2 * x 3) = x 2 := by
      simp only [bU]; omega
    have hc : cU (x 1 + 2 * x 2, x 1 - 2 * x 2, 2 * x 3) = x 3 := by
      simp only [cU]; omega
    refine ⟨(x 1 + 2 * x 2, x 1 - 2 * x 2, 2 * x 3), ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_filter, vecU, Finset.mem_filter, vecU0, Finset.mem_filter,
        mem_vec3]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · simp only
        linear_combination hnorm
      · simp only; omega
      · simp only; omega
      · unfold tauU
        rw [hc, hx3]
    · rw [hy, hb, hc]
      funext i
      fin_cases i
      · simpa using h0.symm
      · rfl
      · rfl
      · rfl

/-! ## The count over all pairs and the Sturm polynomial -/

/-- **The count of (H) for `n = 2m`, `m ≡ 1 (mod 4)`, is `18·sturmU`** of the embedding numbers
by type. -/
theorem hurwitzCount_U {m : ℕ} (hm : m % 4 = 1) (k : ℕ) (hk : k < 9) :
    (hurwitzCount (2 * m) k : ℚ) = 18 * sturmU ((embUType (2 * m) 0).ncard : ℚ)
      ((embUType (2 * m) 2).ncard : ℚ) k := by
  have hP : ∀ a ∈ vec3 (2 * m), (if a.2.2 % 2 = 0 then 1 else 0) +
      (if (rot a).2.2 % 2 = 0 then 1 else 0) +
      (if (rot (rot a)).2.2 % 2 = 0 then 1 else 0) = (1 : ℕ) := by
    intro a ha
    rw [mem_vec3] at ha
    have h1 := sq_mod_eight a.1
    have h2 := sq_mod_eight a.2.1
    have h3 := sq_mod_eight a.2.2
    push_cast at ha
    have hm' : ((m : ℕ) : ℤ) % 4 = 1 := by omega
    simp only [rot, Equiv.coe_fn_mk]
    have h : (a.1 % 2 = 1 ∧ a.2.1 % 2 = 1 ∧ a.2.2 % 2 = 0) ∨
        (a.1 % 2 = 0 ∧ a.2.1 % 2 = 1 ∧ a.2.2 % 2 = 1) ∨
        (a.1 % 2 = 1 ∧ a.2.1 % 2 = 0 ∧ a.2.2 % 2 = 1) := by omega
    rcases h with ⟨h, h', h''⟩ | ⟨h, h', h''⟩ | ⟨h, h', h''⟩ <;> simp [h, h', h'']
  have h9 : hurwitzCount (2 * m) k =
      9 * ∑ a ∈ vecU0 (2 * m), ∑ c ∈ vecU0 (2 * m), pairCount k a c :=
    hurwitzCount_eq_nine (fun a ↦ a.2.2 % 2 = 0) hP k
  have hs : ∀ a, a ∈ vecU0 (2 * m) ↔ flipI a ∈ vecU0 (2 * m) := by
    intro a
    simp only [vecU0, Finset.mem_filter, ← flipI_mem_vec3 a]
    simp only [flipI, Equiv.coe_fn_mk]
    constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨h, by omega⟩
  have hQ : ∀ a ∈ vecU0 (2 * m), (if (a.1 - a.2.1) % 4 = 0 then 1 else 0) +
      (if ((flipI a).1 - (flipI a).2.1) % 4 = 0 then 1 else 0) = (1 : ℕ) := by
    intro a ha
    obtain ⟨o1, o2, -⟩ := vecU0_odd hm ha
    have f1 : (flipI a).1 = a.1 := rfl
    have f2 : (flipI a).2.1 = -a.2.1 := rfl
    have h : ((a.1 - a.2.1) % 4 = 0 ∧ ¬ ((flipI a).1 - (flipI a).2.1) % 4 = 0) ∨
        (¬ (a.1 - a.2.1) % 4 = 0 ∧ ((flipI a).1 - (flipI a).2.1) % 4 = 0) := by
      rw [f1, f2]; omega
    rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
    · simp only [h, h', ite_true, ite_false]
    · simp only [h, h', ite_true, ite_false]
  have h4 : ∑ a ∈ vecU0 (2 * m), ∑ c ∈ vecU0 (2 * m), pairCount k a c =
      4 * ∑ a ∈ vecU (2 * m), ∑ c ∈ vecU (2 * m), pairCount k a c := by
    rw [sum_flip _ hs (fun a ↦ (a.1 - a.2.1) % 4 = 0) hQ
      (fun a ↦ ∑ c ∈ vecU0 (2 * m), pairCount k a c)
      (fun a ↦ Finset.sum_congr rfl fun c _ ↦ pairCount_flip_left k a c)]
    have h2 : ∀ a, ∑ c ∈ vecU0 (2 * m), pairCount k a c =
        2 * ∑ c ∈ vecU (2 * m), pairCount k a c :=
      fun a ↦ sum_flip _ hs (fun a ↦ (a.1 - a.2.1) % 4 = 0) hQ (fun c ↦ pairCount k a c)
        (fun c ↦ pairCount_flip_right k a c)
    simp only [h2, ← Finset.mul_sum, vecU]
    ring
  have h1 : ∑ a ∈ vecU (2 * m), ∑ c ∈ vecU (2 * m), pairCount k a c =
      ∑ a ∈ vecU (2 * m), ∑ c ∈ vecU (2 * m),
        (shellsOfU (if tauU a = tauU c then 0 else 1)).getD k 0 :=
    Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun c hc ↦ pairCount_U hm ha hc k hk
  have h2 : ∑ a ∈ vecU (2 * m), ∑ c ∈ vecU (2 * m),
        (shellsOfU (if tauU a = tauU c then 0 else 1)).getD k 0 =
      ∑ t ∈ ({0, 2} : Finset ℤ), ∑ t' ∈ ({0, 2} : Finset ℤ),
        ((vecU (2 * m)).filter fun a ↦ tauU a = t).card *
          (((vecU (2 * m)).filter fun a ↦ tauU a = t').card *
            (shellsOfU (if t = t' then 0 else 1)).getD k 0) := by
    calc ∑ a ∈ vecU (2 * m), ∑ c ∈ vecU (2 * m),
          (shellsOfU (if tauU a = tauU c then 0 else 1)).getD k 0
        = ∑ a ∈ vecU (2 * m), ∑ t' ∈ ({0, 2} : Finset ℤ),
            ((vecU (2 * m)).filter fun a ↦ tauU a = t').card *
              (shellsOfU (if tauU a = t' then 0 else 1)).getD k 0 :=
          Finset.sum_congr rfl fun a _ ↦ sum_comp_fiber (vecU (2 * m)) tauU {0, 2}
            (fun c hc ↦ tauU_mem hm hc)
            fun t' ↦ (shellsOfU (if tauU a = t' then 0 else 1)).getD k 0
      _ = ∑ t ∈ ({0, 2} : Finset ℤ), ((vecU (2 * m)).filter fun a ↦ tauU a = t).card *
            ∑ t' ∈ ({0, 2} : Finset ℤ), ((vecU (2 * m)).filter fun a ↦ tauU a = t').card *
              (shellsOfU (if t = t' then 0 else 1)).getD k 0 :=
          sum_comp_fiber (vecU (2 * m)) tauU {0, 2} (fun a ha ↦ tauU_mem hm ha)
            fun t ↦ ∑ t' ∈ ({0, 2} : Finset ℤ), ((vecU (2 * m)).filter fun a ↦ tauU a = t').card *
              (shellsOfU (if t = t' then 0 else 1)).getD k 0
      _ = _ := Finset.sum_congr rfl fun t _ ↦ Finset.mul_sum _ _ _
  rw [h9, h4, h1, h2]
  simp only [Finset.sum_insert (show (0 : ℤ) ∉ ({2} : Finset ℤ) by decide), Finset.sum_singleton,
    card_tauU hm, ite_true, show ¬ ((0 : ℤ) = 2) by decide, show ¬ ((2 : ℤ) = 0) by decide,
    ite_false, shellsOfU]
  unfold sturmU
  push_cast
  ring

/-- **(H) for the class `n = 2m`, `m ≡ 1 (mod 4)`**: the count in the Hurwitz order is `576`
times the genus sum, for the coefficients below the Sturm bound. -/
def HurwitzCountU (m : ℕ) [NeZero m] (hD_fund : Int.IsFundamentalDiscr (-(8 * m : ℤ)))
    [NeZero (-(8 * m : ℤ)).natAbs] (hDo : Int.IsFundamentalDiscr (m : ℤ)) : Prop :=
  ∀ k < 9, (hurwitzCount (2 * m) k : ℂ) = 576 * genusSumU m hD_fund hDo k

/-- **The count in the Hurwitz order gives `GenusCountU`.** -/
theorem genusCountU_of_hurwitzCountU {m : ℕ} [NeZero m] (hm : m % 4 = 1)
    (hD_fund : Int.IsFundamentalDiscr (-(8 * m : ℤ))) [NeZero (-(8 * m : ℤ)).natAbs]
    (hDo : Int.IsFundamentalDiscr (m : ℤ)) (h : HurwitzCountU m hD_fund hDo) :
    GenusCountU m hD_fund hDo := by
  intro k hk
  have h1 := hurwitzCount_U hm k hk
  have h2 := h k hk
  have h3 : ((hurwitzCount (2 * m) k : ℚ) : ℂ) = (hurwitzCount (2 * m) k : ℂ) := by norm_cast
  rw [h1] at h3
  push_cast at h3
  linear_combination (1 / 18 : ℂ) * h3 + (1 / 18 : ℂ) * h2

end TauTrack.GrossZagier.TunnellClasses
