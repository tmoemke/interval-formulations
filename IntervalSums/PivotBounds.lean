/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PivotSchedule

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Where inherited search bounds come from

Pivot names are in preorder. Their marks, in contrast, are ordered by
in-order traversal. An inherited lower bound comes from a pivot to the
left of the current mark, and an inherited upper bound comes from one
to the right. This holds even with arbitrary answers to earlier walks.
-/

namespace IntervalSums.Anchor.Search.Requests

/-- Position in the in-order traversal, relative to the subtree whose
root has preorder name o. -/
def orderAt : Requests → ℕ → ℕ → ℕ
  | .empty, _, _ => 0
  | .pivot _ a b, o, i =>
    if o < i then
      if i < o+1+a.size then a.orderAt (o+1) i
      else a.size+1 + b.orderAt (o+1+a.size) i
    else a.size

theorem orderAt_lt (x : Requests) {o i : ℕ} (hi : o ≤ i) (hx : i < o+x.size) :
    x.orderAt o i < x.size := by
  induction x generalizing o with
  | empty => simp only [size] at hx; omega
  | pivot t a b ha hb =>
    rw [size] at hx ⊢
    rw [orderAt]
    split_ifs with h h'
    · have := ha (o := o+1) h h'
      omega
    · have := hb (o := o+1+a.size) (by omega) (by omega)
      omega
    · omega

theorem ancestor_ge (x : Requests) {o i j : ℕ} (ha : x.ancestor o i j) : o ≤ j := by
  induction x generalizing o with
  | empty => exact False.elim ha
  | pivot t a b ha' hb' =>
    obtain ⟨_,hj|hd⟩ := ha
    · exact hj.ge
    split at hd
    · have := ha' hd
      omega
    · have := hb' hd
      omega

def leftOf (x : Requests) (i j : Fin x.size) : Prop := x.orderAt 0 i < x.orderAt 0 j

def guess (x : Requests) {R : ℕ} (m : ℕ) (f : Answers x.size R) (i : Fin x.size) :=
  let w := x.spanAt 0 m f i
  result (extend f i) w.1 w.2

private def decoded (x : Requests) (f : Feedback) (o l h j : ℕ) :=
  let w := x.window f o l h j
  result (f j) w.1 w.2

private theorem window_spec (x : Requests) (f : Feedback) {o l h i : ℕ}
    (hl : l ≤ h) (hi : o ≤ i) (hx : i < o+x.size) :
    let w := x.window f o l h i
    w.1 ≤ w.2 ∧ w.2 ≤ h ∧
    (w.1 = l ∨ ∃ j, x.ancestor o i j ∧ x.orderAt o j < x.orderAt o i ∧
      w.1 = x.decoded f o l h j) ∧
    (w.2 = h ∨ ∃ j, x.ancestor o i j ∧ x.orderAt o i < x.orderAt o j ∧
      w.2 = x.decoded f o l h j) := by
  induction x generalizing o l h with
  | empty => simp only [size] at hx; omega
  | pivot t a b ha hb =>
    rw [size] at hx
    by_cases h0 : o < i
    · have hp := result_bounds (f o) hl
      by_cases h1 : i < o+1+a.size
      · obtain ⟨hw,hp',hl',hh'⟩ := ha hp.1 h0 h1
        simp only [window,if_pos h0,if_pos h1]
        refine ⟨hw,hp'.trans hp.2,?_,?_⟩
        · rcases hl' with hl'|⟨j,hj,hord,hj'⟩
          · exact Or.inl hl'
          have hj₁ : o < j := a.ancestor_ge hj
          have hj₂ := (a.ancestor_lt hj).trans h1
          refine Or.inr ⟨j,⟨h0,Or.inr (by rwa [if_pos h1])⟩,?_,?_⟩
          · simpa only [orderAt,if_pos h0,if_pos h1,if_pos hj₁,if_pos hj₂] using hord
          · simpa only [decoded,window,if_pos hj₁,if_pos hj₂] using hj'
        · rcases hh' with hh'|⟨j,hj,hord,hj'⟩
          · refine Or.inr ⟨o,⟨h0,Or.inl rfl⟩,?_,?_⟩
            · simpa only [orderAt,if_pos h0,if_pos h1,if_neg (lt_irrefl o)] using
                a.orderAt_lt h0 h1
            · simpa only [decoded,window,if_neg (lt_irrefl o)] using hh'
          have hj₁ : o < j := a.ancestor_ge hj
          have hj₂ := (a.ancestor_lt hj).trans h1
          refine Or.inr ⟨j,⟨h0,Or.inr (by rwa [if_pos h1])⟩,?_,?_⟩
          · simpa only [orderAt,if_pos h0,if_pos h1,if_pos hj₁,if_pos hj₂] using hord
          · simpa only [decoded,window,if_pos hj₁,if_pos hj₂] using hj'
      · obtain ⟨hw,hp',hl',hh'⟩ := hb hp.2 (le_of_not_gt h1) (by omega)
        simp only [window,if_pos h0,if_neg h1]
        refine ⟨hw,hp',?_,?_⟩
        · rcases hl' with hl'|⟨j,hj,hord,hj'⟩
          · refine Or.inr ⟨o,⟨h0,Or.inl rfl⟩,?_,?_⟩
            · simp only [orderAt,if_pos h0,if_neg h1,if_neg (lt_irrefl o)]
              omega
            · simpa only [decoded,window,if_neg (lt_irrefl o)] using hl'
          have hj₂ := b.ancestor_ge hj
          have hj₁ : o < j := by omega
          refine Or.inr ⟨j,⟨h0,Or.inr (by rwa [if_neg h1])⟩,?_,?_⟩
          · simpa only [orderAt,if_pos h0,if_neg h1,if_pos hj₁,if_neg (not_lt.mpr hj₂),
              Nat.add_lt_add_iff_left] using hord
          · simpa only [decoded,window,if_pos hj₁,if_neg (not_lt.mpr hj₂)] using hj'
        · rcases hh' with hh'|⟨j,hj,hord,hj'⟩
          · exact Or.inl hh'
          have hj₂ := b.ancestor_ge hj
          have hj₁ : o < j := by omega
          refine Or.inr ⟨j,⟨h0,Or.inr (by rwa [if_neg h1])⟩,?_,?_⟩
          · simpa only [orderAt,if_pos h0,if_neg h1,if_pos hj₁,if_neg (not_lt.mpr hj₂),
              Nat.add_lt_add_iff_left] using hord
          · simpa only [decoded,window,if_pos hj₁,if_neg (not_lt.mpr hj₂)] using hj'
    · simp only [window,if_neg h0]
      exact ⟨hl,le_rfl,Or.inl trivial,Or.inl trivial⟩

/-- The nontrivial bounds of a search have witnesses on the corresponding
side of the searched mark, among its strict ancestors. -/
theorem span_bounds (x : Requests) {R : ℕ} (m : ℕ) (f : Answers x.size R) (i : Fin x.size) :
    let w := x.spanAt 0 m f i
    w.1 ≤ w.2 ∧ w.2 ≤ m ∧
    (w.1 = 0 ∨ ∃ j, x.prior i j ∧ x.leftOf j i ∧ w.1 = x.guess m f j) ∧
    (w.2 = m ∨ ∃ j, x.prior i j ∧ x.leftOf i j ∧ w.2 = x.guess m f j) := by
  obtain ⟨ha,hb,hc,hd⟩ := x.window_spec (extend f) (Nat.zero_le m) (Nat.zero_le i.val)
    (by simp)
  refine ⟨ha,hb,?_,?_⟩
  · rcases hc with h|⟨j,hj,he,h⟩
    · exact Or.inl h
    · exact Or.inr ⟨⟨j,(x.ancestor_lt hj).trans i.isLt⟩,hj,he,h⟩
  · rcases hd with h|⟨j,hj,he,h⟩
    · exact Or.inl h
    · exact Or.inr ⟨⟨j,(x.ancestor_lt hj).trans i.isLt⟩,hj,he,h⟩

end IntervalSums.Anchor.Search.Requests
