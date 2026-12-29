/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CutLifetime

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Counting selected ordinals

The decoder tests the K most recent ordinals. Missing positions contribute
zero, even if the predicate holds at position zero. If all true events pass
the test, every excess unit corresponds to one older live event.
-/

namespace IntervalSums.CutOrdinal
open Finset CutLifetime
noncomputable section

/-- Count the successful tests at ordinals strictly below the cap. -/
def selected (E : Finset ℕ) (j K : ℕ) (P : ℕ → Prop) [DecidablePred P] : ℕ :=
  (List.range K).countP fun q =>
    match recent E j q with
    | none => false
    | some v => decide (P v)

theorem selected_filter (E : Finset ℕ) (j K : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    selected E j K P =
      ((range K).filter fun q => present E j q ∧ P (location E j q)).card := by
  rw [selected, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (List.nodup_range.filter _),
    List.toFinset_filter, List.toFinset_range]
  congr 1
  ext q
  by_cases hp : present E j q <;> simp [recent, hp]

/-- Passing between a successful ordinal and its event is a bijection. -/
theorem selected_card (E : Finset ℕ) (j K : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    selected E j K P =
      (E.filter fun v => v ≤ j ∧ ordinal E v j < K ∧ P v).card := by
  rw [selected_filter]
  refine card_bij' (fun q _ => location E j q) (fun v _ => ordinal E v j) ?_ ?_ ?_ ?_
  · intro q hq
    obtain ⟨hk,hp,ht⟩ := mem_filter.mp hq
    obtain ⟨he,ho⟩ := location_spec hp
    exact mem_filter.mpr ⟨he,location_le ..,ho.trans_lt (mem_range.mp hk),ht⟩
  · intro v hv
    obtain ⟨he,hj,hk,ht⟩ := mem_filter.mp hv
    obtain ⟨hp,hl⟩ := ordinal_location he hj
    exact mem_filter.mpr ⟨mem_range.mpr hk,hp,hl.symm ▸ ht⟩
  · intro q hq
    exact (location_spec (mem_filter.mp hq).2.1).2
  · intro v hv
    obtain ⟨he,hj,_⟩ := mem_filter.mp hv
    exact (ordinal_location he hj).2

/-- The exact start threshold recovers the capped window count. -/
theorem selected_window (E : Finset ℕ) (a j K : ℕ) :
    selected E j K (fun v => a ≤ v) = min K (window E a j).card := by
  rw [selected_filter]
  have h : ((range K).filter fun q => present E j q ∧ a ≤ location E j q) =
      range (min K (window E a j).card) := by
    ext q
    simp only [mem_filter, mem_range, location_threshold, lt_min_iff]
  rw [h, card_range]

/-- Each extra unit is charged to a selected event strictly before a. -/
theorem selected_split (E : Finset ℕ) (a j K : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ v ∈ E, a ≤ v → v ≤ j → P v) :
    selected E j K P = min K (window E a j).card +
      (E.filter fun v => v < a ∧ v ≤ j ∧ ordinal E v j < K ∧ P v).card := by
  rw [← selected_window, selected_card, selected_card,
    ← card_filter_add_card_filter_not (fun v => a ≤ v)]
  congr 2
  · ext v
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨he,hj,hk,_⟩,ha⟩
      exact ⟨he,hj,hk,ha⟩
    · rintro ⟨he,hj,hk,ha⟩
      exact ⟨⟨he,hj,hk,hP v he ha hj⟩,ha⟩
  · ext v
    simp only [mem_filter, not_le]
    tauto


/-- A live false positive at cut j has a last live cut at or after j. -/
theorem selected_split_lifetime (E : Finset ℕ) (a j K : ℕ) {n : ℕ}
    (hj : j ≤ n) (hk : 0 < K) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ v ∈ E, a ≤ v → v ≤ j → P v) :
    selected E j K P = min K (window E a j).card +
      (E.filter fun v => v < a ∧ v ≤ j ∧ j ≤ lastCut E n K v ∧ P v).card := by
  rw [selected_split E a j K P hP]
  congr 2
  ext v
  by_cases hv : v ≤ j
  · simp only [mem_filter, live_through E hv hj hk]
  · simp [hv]

end
end IntervalSums.CutOrdinal
