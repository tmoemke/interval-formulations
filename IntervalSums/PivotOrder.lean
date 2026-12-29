/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PivotBounds

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Monotonicity of the bins in mark order

Each search stays within its inherited inclusive interval. Thus the
answer of a pivot separates the two subtrees even if comparisons fail.
-/

namespace IntervalSums.Anchor.Search.Requests

private def valueAt (x : Requests) (f : Feedback) (o l h i : ℕ) :=
  let w := x.window f o l h i
  result (f i) w.1 w.2

private theorem valueAt_bounds (x : Requests) (f : Feedback) {l h : ℕ}
    (hl : l ≤ h) (o i : ℕ) :
    l ≤ x.valueAt f o l h i ∧ x.valueAt f o l h i ≤ h := by
  obtain ⟨hl',hw,hh'⟩ := x.window_bounds f hl o i
  obtain ⟨ha,hb⟩ := result_bounds (f i) hw
  exact ⟨hl'.trans ha,hb.trans hh'⟩

private theorem valueAt_mono (x : Requests) (f : Feedback) {o l h i j : ℕ}
    (hl : l ≤ h) (hi : o ≤ i) (hi' : i < o+x.size) (hj : o ≤ j) (hj' : j < o+x.size)
    (ho : x.orderAt o i < x.orderAt o j) :
    x.valueAt f o l h i ≤ x.valueAt f o l h j := by
  induction x generalizing o l h with
  | empty => simp only [size] at hi'; omega
  | pivot t a b ha hb =>
    rw [size] at hi' hj'
    have hp := result_bounds (f o) hl
    have hleft := (a.valueAt_bounds f hp.1 (o+1) i).2
    have hright := (b.valueAt_bounds f hp.2 (o+1+a.size) j).1
    rcases hi.eq_or_lt with rfl|hi
    · have h0 : o < j := lt_of_le_of_ne hj (by rintro rfl; exact lt_irrefl _ ho)
      by_cases h1 : j < o+1+a.size
      · simp only [orderAt,if_neg (lt_irrefl o),if_pos h0,if_pos h1] at ho
        exact False.elim (ho.asymm (a.orderAt_lt h0 h1))
      · simpa only [valueAt,window,if_neg (lt_irrefl o),if_pos h0,if_neg h1] using hright
    rcases hj.eq_or_lt with rfl|hj
    · by_cases h1 : i < o+1+a.size
      · simpa only [valueAt,window,if_neg (lt_irrefl o),if_pos hi,if_pos h1] using hleft
      · simp only [orderAt,if_neg (lt_irrefl o),if_pos hi,if_neg h1] at ho
        omega
    by_cases h1 : i < o+1+a.size
    · by_cases h2 : j < o+1+a.size
      · simp only [orderAt,if_pos hi,if_pos hj,if_pos h1,if_pos h2] at ho
        simpa only [valueAt,window,if_pos hi,if_pos hj,if_pos h1,if_pos h2] using
          ha hp.1 hi h1 hj h2 ho
      · simpa only [valueAt,window,if_pos hi,if_pos hj,if_pos h1,if_neg h2] using
          hleft.trans hright
    · by_cases h2 : j < o+1+a.size
      · simp only [orderAt,if_pos hi,if_pos hj,if_neg h1,if_pos h2] at ho
        have : a.orderAt (o+1) j < a.size := a.orderAt_lt hj h2
        omega
      · simp only [orderAt,if_pos hi,if_pos hj,if_neg h1,if_neg h2,
          Nat.add_lt_add_iff_left] at ho
        simpa only [valueAt,window,if_pos hi,if_pos hj,if_neg h1,if_neg h2] using
          hb hp.2 (le_of_not_gt h1) (by omega) (le_of_not_gt h2) (by omega) ho

/-- All guessed bins are ordered by mark index for arbitrary replies.
Distinct marks can occupy the same bin. -/
theorem guess_mono (x : Requests) {R : ℕ} (m : ℕ) (f : Answers x.size R)
    (i j : Fin x.size) (h : x.leftOf i j) :
    x.guess m f i ≤ x.guess m f j :=
  x.valueAt_mono (extend f) (Nat.zero_le m) (Nat.zero_le i.val) (by simp)
    (Nat.zero_le j.val) (by simp) h

end IntervalSums.Anchor.Search.Requests
