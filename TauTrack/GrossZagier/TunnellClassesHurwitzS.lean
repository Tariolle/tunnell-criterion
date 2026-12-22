
import TauTrack.GrossZagier.TunnellClassesHurwitz
import TauTrack.GrossZagier.TunnellClassesGenus

set_option maxHeartbeats 1600000


/-!
For `n ≡ 1 (mod 8)` the vectors `α = (a₁, a₂, a₃)` of norm `n` have exactly one odd coordinate;
those with `a₁` odd are `x i + 2p(j+k) + 2r(j−k)`, the embeddings of `ℤ[√−n]` into
`S = ℤ[i] + 4𝒪_H` (`embS n`).  For two of them the lattice `{b ∈ 𝒪_H : αb − bβ ∈ P⁵}`
(`Glue`) depends only on `(x mod 8, p mod 2, r mod 2)` of both; it is one of eight lattices of
index `16`, each with Gram matrix `gramS`, `gramSa` or `gramSab` according to the sum of the
refined types (`classS_fin`, a finite check; `ncard_commSet_S`).

Summing over all pairs (rotation by `ω = (1+i+j+k)/2`, a factor `9`; the swap `p ↔ r` for
`x ≡ 3 (mod 4)`):

* `hurwitzCount_S : hurwitzCount n m = 18 · sturmS (N₀₀, N₀₁, N₁₀, N₁₁; m)` for `m < 9`;
* `HurwitzCountS n` : `hurwitzCount n m = 576 · genusSumS n m` for `m < 9`, the count (H) in the
  maximal order;
* `genusCountS_of_hurwitzCountS : HurwitzCountS n → GenusCountS n`.
-/

open Quaternion Matrix

namespace TauTrack.GrossZagier.TunnellClasses

open TauTrack.GrossZagier TauTrack.GrossZagier.TunnellQuaternions
  TauTrack.S73.HurwitzEmbeddings TauTrack.S73.HurwitzClassOne
  TauTrack.GrossZagier.GrossHeightTunnell

/-! ## The eight lattices -/

/-- Bases (columns, in `hurB`-coordinates) of the eight lattices `{b : αb − bβ ∈ P⁵}`. -/
def matS : ℕ → Matrix (Fin 4) (Fin 4) ℤ
  | 0 => !![-1, 0, -2, -2; -1, 0, -2, 2; -1, -1, 0, 0; 2, 0, 0, 0]
  | 1 => !![-2, 0, -1, 1; -2, 0, 1, -1; -1, -1, -1, -1; 2, 2, 0, 0]
  | 2 => !![-1, -1, -3, 0; -1, -1, -1, -2; -2, 0, -1, -1; 2, 2, 2, 0]
  | 3 => !![-2, 0, -1, 1; 0, -2, -1, 1; -1, -1, -1, -1; 2, 2, 0, 0]
  | 4 => !![-1, 0, -2, -2; 0, -1, -2, -2; 0, 0, -4, 0; 0, 0, 4, 4]
  | 5 => !![-2, 0, -1, 1; -1, 1, -2, 0; 0, 0, -2, 2; 2, -2, 2, -2]
  | 6 => !![-1, -1, -3, 0; -1, 1, -2, -1; 0, 0, -2, -2; 0, 0, 4, 0]
  | _ => !![-2, 0, -1, 1; -1, 1, -2, 0; -2, 2, 0, 0; 2, -2, 2, -2]

/-- `4·(matS k)⁻¹`. -/
def invS : ℕ → Matrix (Fin 4) (Fin 4) ℤ
  | 0 => !![0, 0, 0, 2; 0, 0, -4, -2; -1, -1, 0, -1; -1, 1, 0, 0]
  | 1 => !![-1, -1, 0, 0; 1, 1, 0, 2; -1, 1, -2, -1; 1, -1, -2, -1]
  | 2 => !![1, 1, -2, 1; 1, -1, 2, 2; -2, 0, 0, -1; 0, -2, 0, -1]
  | 3 => !![-1, 1, 0, 1; 1, -1, 0, 1; -1, -1, -2, -2; 1, 1, -2, 0]
  | 4 => !![-4, 0, 0, -2; 0, -4, 0, -2; 0, 0, -1, 0; 0, 0, 1, 1]
  | 5 => !![-2, 0, 1, 0; -2, 0, -1, -2; 0, -2, -1, -1; 0, -2, 1, -1]
  | 6 => !![-2, -2, 1, -2; -2, 2, -1, -1; 0, 0, 0, 1; 0, 0, -2, -1]
  | _ => !![-2, 0, -1, -1; -2, 0, 1, -1; 0, -2, 1, 0; 0, -2, -1, -2]

/-- The lattice of a pair of residue classes, `16·code + code'`; `0` at incompatible pairs. -/
def tabS : List ℕ :=
  [4, 0, 0, 6, 0, 1, 3, 0, 0, 5, 7, 0, 0, 0, 0, 2, 0, 4, 6, 0, 3, 0, 0, 1, 5, 0, 0, 7, 0, 2, 0,
  0, 0, 6, 4, 0, 1, 0, 0, 3, 7, 0, 0, 5, 0, 0, 2, 0, 6, 0, 0, 4, 0, 3, 1, 0, 0, 7, 5, 0, 2, 0,
  0, 0, 0, 1, 3, 0, 4, 0, 0, 6, 0, 0, 0, 2, 0, 5, 7, 0, 3, 0, 0, 1, 0, 4, 6, 0, 0, 2, 0, 0, 5,
  0, 0, 7, 1, 0, 0, 3, 0, 6, 4, 0, 0, 0, 2, 0, 7, 0, 0, 5, 0, 3, 1, 0, 6, 0, 0, 4, 2, 0, 0, 0,
  0, 7, 5, 0, 0, 5, 7, 0, 0, 0, 0, 2, 4, 0, 0, 6, 0, 1, 3, 0, 5, 0, 0, 7, 0, 2, 0, 0, 0, 4, 6,
  0, 3, 0, 0, 1, 7, 0, 0, 5, 0, 0, 2, 0, 0, 6, 4, 0, 1, 0, 0, 3, 0, 7, 5, 0, 2, 0, 0, 0, 6, 0,
  0, 4, 0, 3, 1, 0, 0, 0, 0, 2, 0, 5, 7, 0, 0, 1, 3, 0, 4, 0, 0, 6, 0, 2, 0, 0, 5, 0, 0, 7, 3,
  0, 0, 1, 0, 4, 6, 0, 0, 0, 2, 0, 7, 0, 0, 5, 1, 0, 0, 3, 0, 6, 4, 0, 2, 0, 0, 0, 0, 7, 5, 0,
  0, 3, 1, 0, 6, 0, 0, 4]

/-- The code of a residue class `(x mod 8, p mod 2, r mod 2)`. -/
def codeS (x p r : ℤ) : ℕ := Int.toNat (x / 2 * 4 + 2 * p + r)

/-- The lattice of a pair of residue classes. -/
def idxS (x p r x' p' r' : ℤ) : ℕ := tabS.getD (16 * codeS x p r + codeS x' p' r') 0

/-- The Gram matrix of the lattice `k`: `0` for `gramS`, `1` for `gramSa`, `2` for `gramSab`. -/
def gtS (k : ℕ) : ℕ := [0, 1, 2, 1, 0, 1, 2, 1].getD k 0

/-- The refined type `2s + t` of `x i + 2p(j+k) + 2r(j−k)`: `(s, t) = (p, r)` for
`x ≡ 1 (mod 4)` and `(r, p)` for `x ≡ 3 (mod 4)`. -/
def typS (x p r : ℤ) : ℤ := if x % 4 = 1 then 2 * p + r else 2 * r + p

/-- The Gram matrix of the sum of two types. -/
def tsumS (t t' : ℤ) : ℕ :=
  [0, 1, 1, 2, 1, 0, 2, 1, 1, 2, 0, 1, 2, 1, 1, 0].getD (Int.toNat (4 * t + t')) 0

/-- `x² ≡ 1 + 8·hS x (mod 16)` for odd residues `x` modulo `8`. -/
def hS (x : ℤ) : ℤ := if x = 3 ∨ x = 5 then 1 else 0

/-- **The classification modulo `P⁵` and `4𝒪`** (a finite check). -/
theorem classS_fin :
    ∀ x ∈ ([1, 3, 5, 7] : List ℤ), ∀ p ∈ ([0, 1] : List ℤ), ∀ r ∈ ([0, 1] : List ℤ),
    ∀ x' ∈ ([1, 3, 5, 7] : List ℤ), ∀ p' ∈ ([0, 1] : List ℤ), ∀ r' ∈ ([0, 1] : List ℤ),
      (hS x + p + r - hS x' - p' - r') % 2 = 0 →
        idxS x p r x' p' r' < 8 ∧
        gtS (idxS x p r x' p' r') = tsumS (typS x p r) (typS x' p' r') ∧
        ∀ w0 ∈ ([0, 1, 2, 3] : List ℤ), ∀ w1 ∈ ([0, 1, 2, 3] : List ℤ),
        ∀ w2 ∈ ([0, 1, 2, 3] : List ℤ), ∀ w3 ∈ ([0, 1, 2, 3] : List ℤ),
          (Glue x (2 * p + 2 * r) (2 * p - 2 * r) x' (2 * p' + 2 * r') (2 * p' - 2 * r')
              w0 w1 w2 w3 ↔
            lat (invS (idxS x p r x' p' r')) w0 w1 w2 w3) := by
  decide +kernel

theorem mem_list4 (t : ℤ) : t % 4 ∈ ([0, 1, 2, 3] : List ℤ) := by
  have h : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  simpa using h

/-- **`Glue` for the class `S` is one of the eight lattices**, determined by the residues. -/
theorem glueS_iff {x p r x' p' r' : ℤ} (hx : x ∈ ([1, 3, 5, 7] : List ℤ))
    (hp : p ∈ ([0, 1] : List ℤ)) (hr : r ∈ ([0, 1] : List ℤ)) (hx' : x' ∈ ([1, 3, 5, 7] : List ℤ))
    (hp' : p' ∈ ([0, 1] : List ℤ)) (hr' : r' ∈ ([0, 1] : List ℤ))
    (hc : (hS x + p + r - hS x' - p' - r') % 2 = 0) (qx qp qr qx' qp' qr' : ℤ) (w : Fin 4 → ℤ) :
    Glue (x + 8 * qx) (2 * (p + 2 * qp) + 2 * (r + 2 * qr)) (2 * (p + 2 * qp) - 2 * (r + 2 * qr))
        (x' + 8 * qx') (2 * (p' + 2 * qp') + 2 * (r' + 2 * qr'))
        (2 * (p' + 2 * qp') - 2 * (r' + 2 * qr')) (w 0) (w 1) (w 2) (w 3) ↔
      lat (invS (idxS x p r x' p' r')) (w 0) (w 1) (w 2) (w 3) := by
  have e1 : x + 8 * qx = x + 4 * (2 * qx) := by ring
  have e2 : 2 * (p + 2 * qp) + 2 * (r + 2 * qr) = (2 * p + 2 * r) + 4 * (qp + qr) := by ring
  have e3 : 2 * (p + 2 * qp) - 2 * (r + 2 * qr) = (2 * p - 2 * r) + 4 * (qp - qr) := by ring
  have e1' : x' + 8 * qx' = x' + 4 * (2 * qx') := by ring
  have e2' : 2 * (p' + 2 * qp') + 2 * (r' + 2 * qr') = (2 * p' + 2 * r') + 4 * (qp' + qr') := by
    ring
  have e3' : 2 * (p' + 2 * qp') - 2 * (r' + 2 * qr') = (2 * p' - 2 * r') + 4 * (qp' - qr') := by
    ring
  rw [e1, e2, e3, e1', e2', e3',
    glue_shift_left _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨qx + qp, by ring⟩,
    glue_shift_right _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨qx' + qp', by ring⟩]
  have hw : ∀ i, w i = w i % 4 + 4 * (w i / 4) := fun i ↦ by omega
  obtain ⟨f1, hf1⟩ : ∃ f, x' = x + 2 * f := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx hx'
    exact ⟨(x' - x) / 2, by omega⟩
  have hf2 : 2 * p' + 2 * r' = (2 * p + 2 * r) + 2 * (p' + r' - p - r) := by ring
  have hf3 : 2 * p' - 2 * r' = (2 * p - 2 * r) + 2 * (p' - r' - p + r) := by ring
  have key := glue_shift_w x (2 * p + 2 * r) (2 * p - 2 * r) f1 (p' + r' - p - r)
    (p' - r' - p + r) (w 0 % 4) (w 1 % 4) (w 2 % 4) (w 3 % 4) (w 0 / 4) (w 1 / 4) (w 2 / 4)
    (w 3 / 4)
  rw [← hf1, ← hf2, ← hf3, ← hw 0, ← hw 1, ← hw 2, ← hw 3] at key
  have key2 := lat_shift (invS (idxS x p r x' p' r')) (w 0 % 4) (w 1 % 4) (w 2 % 4) (w 3 % 4)
    (w 0 / 4) (w 1 / 4) (w 2 / 4) (w 3 / 4)
  rw [← hw 0, ← hw 1, ← hw 2, ← hw 3] at key2
  rw [key, key2]
  exact (classS_fin x hx p hp r hr x' hx' p' hp' r' hr' hc).2.2 _ (mem_list4 _) _ (mem_list4 _) _
    (mem_list4 _) _ (mem_list4 _)

/-- The shells of the Gram matrices `gramS`, `gramSa`, `gramSab`. -/
def shellsOfS : ℕ → List ℕ
  | 0 => shellsS
  | 1 => shellsSa
  | _ => shellsSab

theorem shell_latS (k : ℕ) (hk : k < 8) (m : ℕ) (hm : m < 9) :
    {b : B2 | (∃ w : Fin 4 → ℤ, b = ofCoord hurB w ∧ ∀ i, (4 : ℤ) ∣ (invS k *ᵥ w) i) ∧
        nrd b = m}.ncard = (shellsOfS (gtS k)).getD m 0 := by
  interval_cases k
  · exact (shell_lattice gramS.G gramS.symm (matS 0) (invS 0) (by decide) (by decide)
      (by decide) m).trans (shells_gramS m hm)
  · exact (shell_lattice gramSa.G gramSa.symm (matS 1) (invS 1) (by decide) (by decide)
      (by decide) m).trans (shells_gramSa m hm)
  · exact (shell_lattice gramSab.G gramSab.symm (matS 2) (invS 2) (by decide) (by decide)
      (by decide) m).trans (shells_gramSab m hm)
  · exact (shell_lattice gramSa.G gramSa.symm (matS 3) (invS 3) (by decide) (by decide)
      (by decide) m).trans (shells_gramSa m hm)
  · exact (shell_lattice gramS.G gramS.symm (matS 4) (invS 4) (by decide) (by decide)
      (by decide) m).trans (shells_gramS m hm)
  · exact (shell_lattice gramSa.G gramSa.symm (matS 5) (invS 5) (by decide) (by decide)
      (by decide) m).trans (shells_gramSa m hm)
  · exact (shell_lattice gramSab.G gramSab.symm (matS 6) (invS 6) (by decide) (by decide)
      (by decide) m).trans (shells_gramSab m hm)
  · exact (shell_lattice gramSa.G gramSa.symm (matS 7) (invS 7) (by decide) (by decide)
      (by decide) m).trans (shells_gramSa m hm)

/-- **The count for one pair of embeddings into `S`**: the shell of the class lattice of the sum
of the refined types. -/
theorem ncard_commSet_S {x p r x' p' r' : ℤ} (hx : x ∈ ([1, 3, 5, 7] : List ℤ))
    (hp : p ∈ ([0, 1] : List ℤ)) (hr : r ∈ ([0, 1] : List ℤ)) (hx' : x' ∈ ([1, 3, 5, 7] : List ℤ))
    (hp' : p' ∈ ([0, 1] : List ℤ)) (hr' : r' ∈ ([0, 1] : List ℤ))
    (hc : (hS x + p + r - hS x' - p' - r') % 2 = 0) (qx qp qr qx' qp' qr' : ℤ) (m : ℕ)
    (hm : m < 9) :
    (commSet
      (pureQ (x + 8 * qx) (2 * (p + 2 * qp) + 2 * (r + 2 * qr))
        (2 * (p + 2 * qp) - 2 * (r + 2 * qr)))
      (pureQ (x' + 8 * qx') (2 * (p' + 2 * qp') + 2 * (r' + 2 * qr'))
        (2 * (p' + 2 * qp') - 2 * (r' + 2 * qr'))) m).ncard =
      (shellsOfS (tsumS (typS x p r) (typS x' p' r'))).getD m 0 := by
  obtain ⟨hlt, hgt, -⟩ := classS_fin x hx p hp r hr x' hx' p' hp' r' hr' hc
  rw [commSet_pureQ, ← hgt, ← shell_latS _ hlt m hm]
  congr 1
  ext b
  simp only [Set.mem_ofPred_eq, glueS_iff hx hp hr hx' hp' hr' hc, lat_iff_mulVec]

/-! ## The vectors with odd first coordinate and their types -/

/-- The vectors of norm `n` with odd first coordinate: `x i + 2p(j+k) + 2r(j−k)`. -/
def vecS (n : ℕ) : Finset (ℤ × ℤ × ℤ) := (vec3 n).filter fun a ↦ a.1 % 2 = 1

/-- The coordinate `p` on `2(j+k)`. -/
def pS (a : ℤ × ℤ × ℤ) : ℤ := (a.2.1 + a.2.2) / 4

/-- The coordinate `r` on `2(j−k)`. -/
def rS (a : ℤ × ℤ × ℤ) : ℤ := (a.2.1 - a.2.2) / 4

theorem vecS_param {n : ℕ} (hn : n % 8 = 1) {a : ℤ × ℤ × ℤ} (ha : a ∈ vecS n) :
    a.1 % 2 = 1 ∧ a.2.1 = 2 * pS a + 2 * rS a ∧ a.2.2 = 2 * pS a - 2 * rS a ∧
      a.1 ^ 2 + 8 * pS a ^ 2 + 8 * rS a ^ 2 = n := by
  rw [vecS, Finset.mem_filter, mem_vec3] at ha
  obtain ⟨hnorm, hodd⟩ := ha
  have h1 := sq_mod_eight a.1
  have h2 := sq_mod_eight a.2.1
  have h3 := sq_mod_eight a.2.2
  have hn' : ((n : ℕ) : ℤ) % 8 = 1 := by omega
  obtain ⟨p, hp⟩ : ∃ p, p = pS a := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = rS a := ⟨_, rfl⟩
  rw [← hp, ← hr]
  unfold pS at hp
  unfold rS at hr
  have e1 : a.2.1 = 2 * p + 2 * r := by omega
  have e2 : a.2.2 = 2 * p - 2 * r := by omega
  refine ⟨hodd, e1, e2, ?_⟩
  have e3 : a.2.1 ^ 2 + a.2.2 ^ 2 = 8 * p ^ 2 + 8 * r ^ 2 := by rw [e1, e2]; ring
  linarith

/-- `x² + 8p² + 8r²` modulo `16`. -/
theorem norm_mod16 (x p r : ℤ) (hx : x % 2 = 1) :
    (x ^ 2 + 8 * p ^ 2 + 8 * r ^ 2) % 16 =
      (1 + 8 * hS (x % 8) + 8 * (p % 2) + 8 * (r % 2)) % 16 := by
  have h1 : x ^ 2 % 16 = 1 + 8 * hS (x % 8) := by
    have hx8 : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
    obtain ⟨q, hq⟩ : ∃ q, x = 8 * q + x % 8 := ⟨x / 8, by omega⟩
    rcases hx8 with h | h | h | h <;> rw [h] at hq ⊢ <;> subst hq
    · have e : (8 * q + 1) ^ 2 = 16 * (4 * q ^ 2 + q) + 1 := by ring
      have e' : hS 1 = 0 := by decide
      rw [e, e']; omega
    · have e : (8 * q + 3) ^ 2 = 16 * (4 * q ^ 2 + 3 * q) + 9 := by ring
      have e' : hS 3 = 1 := by decide
      rw [e, e']; omega
    · have e : (8 * q + 5) ^ 2 = 16 * (4 * q ^ 2 + 5 * q + 1) + 9 := by ring
      have e' : hS 5 = 1 := by decide
      rw [e, e']; omega
    · have e : (8 * q + 7) ^ 2 = 16 * (4 * q ^ 2 + 7 * q + 3) + 1 := by ring
      have e' : hS 7 = 0 := by decide
      rw [e, e']; omega
  have h2 := sq_mod_two p
  have h3 := sq_mod_two r
  omega

/-- The refined type of a vector of `vecS n`. -/
def tauS (a : ℤ × ℤ × ℤ) : ℤ := typS (a.1 % 8) (pS a % 2) (rS a % 2)

/-- The type `2s + t`, `(s, t) = (p, r) mod 2`, of a vector of `vecS n`. -/
def tau0 (a : ℤ × ℤ × ℤ) : ℤ := 2 * (pS a % 2) + rS a % 2

/-- **The count for a pair of vectors of `vecS n`.** -/
theorem pairCount_S {n : ℕ} (hn : n % 8 = 1) {a c : ℤ × ℤ × ℤ} (ha : a ∈ vecS n)
    (hc : c ∈ vecS n) (m : ℕ) (hm : m < 9) :
    pairCount m a c = (shellsOfS (tsumS (tauS a) (tauS c))).getD m 0 := by
  obtain ⟨ao, a1, a2, an⟩ := vecS_param hn ha
  obtain ⟨co, c1, c2, cn⟩ := vecS_param hn hc
  have ea : pureQ a.1 a.2.1 a.2.2 = pureQ (a.1 % 8 + 8 * (a.1 / 8))
      (2 * (pS a % 2 + 2 * (pS a / 2)) + 2 * (rS a % 2 + 2 * (rS a / 2)))
      (2 * (pS a % 2 + 2 * (pS a / 2)) - 2 * (rS a % 2 + 2 * (rS a / 2))) := by
    congr 1 <;> omega
  have ec : pureQ c.1 c.2.1 c.2.2 = pureQ (c.1 % 8 + 8 * (c.1 / 8))
      (2 * (pS c % 2 + 2 * (pS c / 2)) + 2 * (rS c % 2 + 2 * (rS c / 2)))
      (2 * (pS c % 2 + 2 * (pS c / 2)) - 2 * (rS c % 2 + 2 * (rS c / 2))) := by
    congr 1 <;> omega
  have ma := norm_mod16 a.1 (pS a) (rS a) ao
  have mc := norm_mod16 c.1 (pS c) (rS c) co
  rw [an] at ma
  rw [cn] at mc
  have hx : ∀ t : ℤ, t % 2 = 1 → t % 8 ∈ ([1, 3, 5, 7] : List ℤ) := by
    intro t ht
    have : t % 8 = 1 ∨ t % 8 = 3 ∨ t % 8 = 5 ∨ t % 8 = 7 := by omega
    simpa using this
  have hp : ∀ t : ℤ, t % 2 ∈ ([0, 1] : List ℤ) := by
    intro t
    have : t % 2 = 0 ∨ t % 2 = 1 := by omega
    simpa using this
  rw [pairCount, ea, ec]
  exact ncard_commSet_S (hx _ ao) (hp _) (hp _) (hx _ co) (hp _) (hp _) (by omega) _ _ _ _ _ _ m hm

/-- The swap of `p` and `r` on the vectors with `x ≡ 3 (mod 4)`. -/
def iotaS (a : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := if a.1 % 4 = 1 then a else (a.1, a.2.1, -a.2.2)

theorem iotaS_mem {n : ℕ} {a : ℤ × ℤ × ℤ} (ha : a ∈ vecS n) : iotaS a ∈ vecS n := by
  unfold iotaS
  split_ifs
  · exact ha
  · rw [vecS, Finset.mem_filter, mem_vec3] at ha ⊢
    simpa using ha

theorem iotaS_iotaS (a : ℤ × ℤ × ℤ) : iotaS (iotaS a) = a := by
  unfold iotaS
  split_ifs <;> simp_all

theorem tauS_eq (a : ℤ × ℤ × ℤ) : tauS a = tau0 (iotaS a) := by
  have h4 : a.1 % 8 % 4 = a.1 % 4 := by omega
  unfold tauS typS tau0 iotaS
  rw [h4]
  split_ifs with h
  · rfl
  · simp only [pS, rS, ← sub_eq_add_neg, sub_neg_eq_add]

theorem sum_tauS (n : ℕ) (H : ℤ → ℤ → ℕ) :
    ∑ a ∈ vecS n, ∑ c ∈ vecS n, H (tauS a) (tauS c) =
      ∑ a ∈ vecS n, ∑ c ∈ vecS n, H (tau0 a) (tau0 c) := by
  refine Finset.sum_nbij' iotaS iotaS (fun a ha ↦ iotaS_mem ha) (fun a ha ↦ iotaS_mem ha)
    (fun a _ ↦ iotaS_iotaS a) (fun a _ ↦ iotaS_iotaS a) fun a _ ↦ ?_
  refine Finset.sum_nbij' iotaS iotaS (fun a ha ↦ iotaS_mem ha) (fun a ha ↦ iotaS_mem ha)
    (fun a _ ↦ iotaS_iotaS a) (fun a _ ↦ iotaS_iotaS a) fun c _ ↦ ?_
  rw [tauS_eq a, tauS_eq c]

theorem tau0_mem (a : ℤ × ℤ × ℤ) : tau0 a ∈ ({0, 1, 2, 3} : Finset ℤ) := by
  have : tau0 a = 0 ∨ tau0 a = 1 ∨ tau0 a = 2 ∨ tau0 a = 3 := by unfold tau0; omega
  simpa using this

/-- **The vectors of a given type are the embeddings of that type.** -/
theorem card_tau0 {n : ℕ} (hn : n % 8 = 1) {s t : ℤ} (ht : t = 0 ∨ t = 1) :
    ((vecS n).filter fun a ↦ tau0 a = 2 * s + t).card = (embSType n s t).ncard := by
  rw [← Set.ncard_coe_finset]
  have hn0 : 0 < n := by omega
  refine Set.ncard_congr (fun a _ ↦ ![-(2 * n : ℤ), a.1, pS a, rS a]) ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_coe, Finset.mem_filter] at ha
    obtain ⟨ao, a1, a2, an⟩ := vecS_param hn ha.1
    have h0 := ha.2
    unfold tau0 at h0
    refine ⟨(mem_embS_iff hn0 _).mpr ⟨by simp, by simpa using an⟩, ?_, ?_⟩
    · simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      omega
    · simp only [Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      omega
  · intro a b ha hb h
    rw [Finset.mem_coe, Finset.mem_filter] at ha hb
    obtain ⟨-, a1, a2, -⟩ := vecS_param hn ha.1
    obtain ⟨-, b1, b2, -⟩ := vecS_param hn hb.1
    have e1 := congrFun h 1
    have e2 := congrFun h 2
    have e3 := congrFun h 3
    simp only [Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at e1 e2 e3
    refine Prod.ext e1 (Prod.ext ?_ ?_)
    · rw [a1, b1, e2, e3]
    · rw [a2, b2, e2, e3]
  · intro x hx
    obtain ⟨hemb, hx2, hx3⟩ := hx
    obtain ⟨h0, hnorm⟩ := (mem_embS_iff hn0 x).mp hemb
    have hodd : x 1 % 2 = 1 := by
      have h1 := sq_mod_eight (x 1)
      have hn' : ((n : ℕ) : ℤ) % 8 = 1 := by omega
      omega
    have hp : pS (x 1, 2 * x 2 + 2 * x 3, 2 * x 2 - 2 * x 3) = x 2 := by
      simp only [pS]; omega
    have hr : rS (x 1, 2 * x 2 + 2 * x 3, 2 * x 2 - 2 * x 3) = x 3 := by
      simp only [rS]; omega
    refine ⟨(x 1, 2 * x 2 + 2 * x 3, 2 * x 2 - 2 * x 3), ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_filter, vecS, Finset.mem_filter, mem_vec3]
      refine ⟨⟨?_, hodd⟩, ?_⟩
      · simp only
        linear_combination hnorm
      · unfold tau0
        rw [hp, hr, hx2, hx3]
    · rw [hp, hr]
      funext i
      fin_cases i
      · simpa using h0.symm
      · rfl
      · rfl
      · rfl

/-! ## The count over all pairs and the Sturm polynomial -/

/-- **The count of (H) for `n ≡ 1 (mod 8)` is `18·sturmS`** of the embedding numbers by type. -/
theorem hurwitzCount_S {n : ℕ} (hn : n % 8 = 1) (m : ℕ) (hm : m < 9) :
    (hurwitzCount n m : ℚ) = 18 * sturmS ((embSType n 0 0).ncard : ℚ)
      ((embSType n 0 1).ncard : ℚ) ((embSType n 1 0).ncard : ℚ) ((embSType n 1 1).ncard : ℚ) m := by
  have hP : ∀ a ∈ vec3 n, (if a.1 % 2 = 1 then 1 else 0) + (if (rot a).1 % 2 = 1 then 1 else 0) +
      (if (rot (rot a)).1 % 2 = 1 then 1 else 0) = (1 : ℕ) := by
    intro a ha
    rw [mem_vec3] at ha
    have h1 := sq_mod_eight a.1
    have h2 := sq_mod_eight a.2.1
    have h3 := sq_mod_eight a.2.2
    have hn' : ((n : ℕ) : ℤ) % 8 = 1 := by omega
    simp only [rot, Equiv.coe_fn_mk]
    have h : (a.1 % 2 = 1 ∧ a.2.1 % 2 = 0 ∧ a.2.2 % 2 = 0) ∨
        (a.1 % 2 = 0 ∧ a.2.1 % 2 = 1 ∧ a.2.2 % 2 = 0) ∨
        (a.1 % 2 = 0 ∧ a.2.1 % 2 = 0 ∧ a.2.2 % 2 = 1) := by omega
    rcases h with ⟨h, h', h''⟩ | ⟨h, h', h''⟩ | ⟨h, h', h''⟩ <;> simp [h, h', h'']
  have h9 : hurwitzCount n m = 9 * ∑ a ∈ vecS n, ∑ c ∈ vecS n, pairCount m a c :=
    hurwitzCount_eq_nine (fun a ↦ a.1 % 2 = 1) hP m
  have h1 : ∑ a ∈ vecS n, ∑ c ∈ vecS n, pairCount m a c =
      ∑ a ∈ vecS n, ∑ c ∈ vecS n, (shellsOfS (tsumS (tau0 a) (tau0 c))).getD m 0 := by
    rw [← sum_tauS n fun t t' ↦ (shellsOfS (tsumS t t')).getD m 0]
    exact Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun c hc ↦
      pairCount_S hn ha hc m hm
  have h2 : ∑ a ∈ vecS n, ∑ c ∈ vecS n, (shellsOfS (tsumS (tau0 a) (tau0 c))).getD m 0 =
      ∑ t ∈ ({0, 1, 2, 3} : Finset ℤ), ∑ t' ∈ ({0, 1, 2, 3} : Finset ℤ),
        ((vecS n).filter fun a ↦ tau0 a = t).card *
          (((vecS n).filter fun a ↦ tau0 a = t').card * (shellsOfS (tsumS t t')).getD m 0) := by
    calc ∑ a ∈ vecS n, ∑ c ∈ vecS n, (shellsOfS (tsumS (tau0 a) (tau0 c))).getD m 0
        = ∑ a ∈ vecS n, ∑ t' ∈ ({0, 1, 2, 3} : Finset ℤ),
            ((vecS n).filter fun a ↦ tau0 a = t').card *
              (shellsOfS (tsumS (tau0 a) t')).getD m 0 :=
          Finset.sum_congr rfl fun a _ ↦ sum_comp_fiber (vecS n) tau0 {0, 1, 2, 3}
            (fun c _ ↦ tau0_mem c) fun t' ↦ (shellsOfS (tsumS (tau0 a) t')).getD m 0
      _ = ∑ t ∈ ({0, 1, 2, 3} : Finset ℤ), ((vecS n).filter fun a ↦ tau0 a = t).card *
            ∑ t' ∈ ({0, 1, 2, 3} : Finset ℤ), ((vecS n).filter fun a ↦ tau0 a = t').card *
              (shellsOfS (tsumS t t')).getD m 0 :=
          sum_comp_fiber (vecS n) tau0 {0, 1, 2, 3} (fun a _ ↦ tau0_mem a)
            fun t ↦ ∑ t' ∈ ({0, 1, 2, 3} : Finset ℤ), ((vecS n).filter fun a ↦ tau0 a = t').card *
              (shellsOfS (tsumS t t')).getD m 0
      _ = _ := Finset.sum_congr rfl fun t _ ↦ Finset.mul_sum _ _ _
  have k0 : ((vecS n).filter fun a ↦ tau0 a = 0).card = (embSType n 0 0).ncard := by
    simpa using card_tau0 hn (s := 0) (t := 0) (Or.inl rfl)
  have k1 : ((vecS n).filter fun a ↦ tau0 a = 1).card = (embSType n 0 1).ncard := by
    simpa using card_tau0 hn (s := 0) (t := 1) (Or.inr rfl)
  have k2 : ((vecS n).filter fun a ↦ tau0 a = 2).card = (embSType n 1 0).ncard := by
    simpa using card_tau0 hn (s := 1) (t := 0) (Or.inl rfl)
  have k3 : ((vecS n).filter fun a ↦ tau0 a = 3).card = (embSType n 1 1).ncard := by
    have h := card_tau0 hn (s := 1) (t := 1) (Or.inr rfl)
    norm_num at h
    exact h
  rw [h9, h1, h2]
  simp only [Finset.sum_insert (show (0 : ℤ) ∉ ({1, 2, 3} : Finset ℤ) by decide),
    Finset.sum_insert (show (1 : ℤ) ∉ ({2, 3} : Finset ℤ) by decide),
    Finset.sum_insert (show (2 : ℤ) ∉ ({3} : Finset ℤ) by decide), Finset.sum_singleton,
    k0, k1, k2, k3,
    show tsumS 0 0 = 0 from rfl, show tsumS 0 1 = 1 from rfl, show tsumS 0 2 = 1 from rfl,
    show tsumS 0 3 = 2 from rfl, show tsumS 1 0 = 1 from rfl, show tsumS 1 1 = 0 from rfl,
    show tsumS 1 2 = 2 from rfl, show tsumS 1 3 = 1 from rfl, show tsumS 2 0 = 1 from rfl,
    show tsumS 2 1 = 2 from rfl, show tsumS 2 2 = 0 from rfl, show tsumS 2 3 = 1 from rfl,
    show tsumS 3 0 = 2 from rfl, show tsumS 3 1 = 1 from rfl, show tsumS 3 2 = 1 from rfl,
    show tsumS 3 3 = 0 from rfl, shellsOfS]
  unfold sturmS
  push_cast
  ring

/-- **(H) for the class `n ≡ 1 (mod 8)`**: the count in the Hurwitz order is `576` times the
genus sum, for the coefficients below the Sturm bound. -/
def HurwitzCountS (n : ℕ) [NeZero n] (hD_fund : Int.IsFundamentalDiscr (-(4 * n : ℤ)))
    [NeZero (-(4 * n : ℤ)).natAbs] (hDo : Int.IsFundamentalDiscr (n : ℤ)) : Prop :=
  ∀ m < 9, (hurwitzCount n m : ℂ) = 576 * genusSumS n hD_fund hDo m

/-- **The count in the Hurwitz order gives `GenusCountS`.** -/
theorem genusCountS_of_hurwitzCountS {n : ℕ} [NeZero n] (hn : n % 8 = 1)
    (hD_fund : Int.IsFundamentalDiscr (-(4 * n : ℤ))) [NeZero (-(4 * n : ℤ)).natAbs]
    (hDo : Int.IsFundamentalDiscr (n : ℤ)) (h : HurwitzCountS n hD_fund hDo) :
    GenusCountS n hD_fund hDo := by
  intro m hm
  have h1 := hurwitzCount_S hn m hm
  have h2 := h m hm
  have h3 : ((hurwitzCount n m : ℚ) : ℂ) = (hurwitzCount n m : ℂ) := by norm_cast
  rw [h1] at h3
  push_cast at h3
  linear_combination (1 / 18 : ℂ) * h3 + (1 / 18 : ℂ) * h2

end TauTrack.GrossZagier.TunnellClasses
