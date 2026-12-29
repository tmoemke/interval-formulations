/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CutCode
public import IntervalSums.CutOrdinal
public import IntervalSums.CutMass

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A common list at each cut

The list depends only on the starts, levels, prices and caps. We first
construct one record per ordinal from a fixed nested event sequence.
One entry combines all the records in both reading directions.
-/

namespace IntervalSums.CutEntry
open CutLifetime CutMass CutCode
variable {I : Type} [Fintype I] {k m h K : ℕ}

structure Data (I : Type) [Fintype I] (k m h K : ℕ) where
  w : I → ℕ
  lev : I → ℕ
  start : I → ℕ
  cap : ℕ → ℕ
  weight : ∑ i, w i ≤ 2*m
  levels : ∀ i, lev i ≤ h
  caps : ∀ t ≤ h, cap t ≤ K

structure Events (h : ℕ) where
  atLevel : ℕ → Finset ℕ
  nested : ∀ t < h, atLevel (t+1) ⊆ atLevel t

namespace Data
variable (D : Data I k m h K)

def through (t x : ℕ) := total D.w D.lev D.start k h t x

def accepts (i : I) (v j : ℕ) : Prop :=
  D.through (D.lev i) (D.start i) ≤ CutMass.threshold D.w D.lev D.start k h (D.lev i) v j

instance (i : I) (v j : ℕ) : Decidable (D.accepts i v j) :=
  inferInstanceAs (Decidable (D.through (D.lev i) (D.start i) ≤
    CutMass.threshold D.w D.lev D.start k h (D.lev i) v j))

theorem accepts_mono (i : I) (v : ℕ) {j l : ℕ} (hj : j ≤ l) (ha : D.accepts i v j) :
    D.accepts i v l :=
  Nat.le_trans ha (threshold_mono _ _ _ _ _ _ _ hj)

theorem accepts_true (i : I) {v j : ℕ} (hv : D.start i ≤ v) : D.accepts i v j := by
  apply Nat.le_trans (total_mono D.w D.lev D.start k h (D.lev i) hv)
  exact (CutCounters.roundUp_bounds (CutCounters.grid_pos _ (by positivity : 0 < (2 : ℕ)^h) _) _).1

def decode (j skip : ℕ) (rows : List (List Row)) (i : I) :=
  if D.start i ≤ j then
    readCounter (2^h) (D.lev i) (D.through (D.lev i) j) (D.through (D.lev i) (D.start i))
      skip (D.cap (D.lev i)) rows
  else 0

theorem decode_le (j skip : ℕ) (rows : List (List Row)) (i : I) :
    D.decode j skip rows i ≤ D.cap (D.lev i) := by
  unfold decode
  split
  · exact readCounter_le ..
  · exact Nat.zero_le _

variable (E : Events h)
noncomputable section

def atRank (j q t : ℕ) : Option ℕ :=
  (recent (E.atLevel t) j q).map (D.through t)

theorem atRank_mass (hz : ∀ i, 0 < D.start i) (j q t : ℕ) :
    (D.atRank E j q t).getD 0 = D.through t (location (E.atLevel t) j q) := by
  unfold atRank recent
  split
  · rfl
  · next hp =>
    rw [absent_zero hp]
    simp [through, total, fun i => Nat.not_le.mpr (hz i)]

def record (hz : ∀ i, 0 < D.start i) (j q : ℕ) : Rank k (2^h) m h where
  totals t := D.through t j
  hits := D.atRank E j q
  hit_le t _ := by
    rw [D.atRank_mass E hz]
    exact total_mono _ _ _ _ _ _ (location_le ..)
  total_le t _ := (total_le D.w D.lev D.start k h t j).trans (Nat.mul_le_mul_right _ D.weight)
  gapStep t ht := by
    simp only [CutCode.gap, D.atRank_mass E hz]
    exact gap_adjacent D.w D.start k D.levels ht (nested_locations E.atLevel (E.nested t ht) j q)
      (location_le ..)

def records (hz : ∀ i, 0 < D.start i) (j : ℕ) :=
  (List.range K).map (D.record E hz j)

@[simp] theorem length_records (hz : ∀ i, 0 < D.start i) (j : ℕ) :
    (D.records E hz j).length = K := by simp [records]

theorem take_records (hz : ∀ i, 0 < D.start i) (j : ℕ) {c : ℕ} (hc : c ≤ K) :
    (D.records E hz j).take c = (List.range c).map (D.record E hz j) := by
  rw [records, ← List.map_take, List.take_range, min_eq_left hc]

def proposed (j : ℕ) (i : I) :=
  if D.start i ≤ j then
    CutOrdinal.selected (E.atLevel (D.lev i)) j (D.cap (D.lev i)) (fun v => D.accepts i v j)
  else 0

theorem proposed_le (j : ℕ) (i : I) : D.proposed E j i ≤ D.cap (D.lev i) := by
  unfold proposed CutOrdinal.selected
  split
  · exact List.countP_le_length.trans (by simp)
  · exact Nat.zero_le _

theorem decode_records (hz : ∀ i, 0 < D.start i) (j skip : ℕ)
    (ds : List (Rank k (2^h) m h))
    (he : ∀ c ≤ K, (ds.drop skip).take c = (D.records E hz j).take c) :
    D.decode j skip (ds.map Rank.rows) = D.proposed E j := by
  funext i
  have ht := D.levels i
  have hs := (he _ (D.caps _ ht)).trans (D.take_records E hz j (D.caps _ ht))
  unfold decode proposed CutOrdinal.selected
  split
  · rw [readCounter_rows (by positivity) ht ds _ _ _ (by
      intro A hA
      rw [hs] at hA
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp hA
      rfl), hs, List.countP_map]
    apply List.countP_congr
    intro q _
    simp only [Function.comp_apply, record, atRank, CutCode.threshold]
    cases recent (E.atLevel (D.lev i)) j q <;> rfl
  · rfl

end
end Data

/-- No event sets occur in the definition of the list. The left stream is
read at j and the reflected stream at n-j. -/
def lists (A B : Data I k m h K) (n j : ℕ) :=
  (CutCode.candidates k m h K).map fun rs =>
    (A.decode j 0 rs, B.decode (n-j) K rs)

theorem length_lists (A B : Data I k m h K) (n j : ℕ) :
    (lists A B n j).length = 2^(2*K * rankBits k m h) := by
  rw [lists, List.length_map, length_candidates]

theorem pair_mem (A B : Data I k m h K) (E F : Events h) (hk : 0 < k) (hm : 0 < m)
    (ha : ∀ i, 0 < A.start i) (hb : ∀ i, 0 < B.start i) (n j : ℕ) :
    (A.proposed E j, B.proposed F (n-j)) ∈ lists A B n j := by
  let ds := A.records E ha j ++ B.records F hb (n-j)
  have hd : ds.length = 2*K := by simp [ds, two_mul]
  refine List.mem_map.mpr ⟨ds.map Rank.rows, rows_mem_candidates hk (by positivity) hm ds hd,
    Prod.ext (A.decode_records E ha j 0 ds ?_) (B.decode_records F hb (n-j) K ds ?_)⟩
  · intro c hc
    rw [List.drop_zero]
    exact List.take_append_of_le_length (by simpa using hc)
  · intro c _
    unfold ds
    rw [List.drop_left' (A.length_records E ha j)]

end IntervalSums.CutEntry
