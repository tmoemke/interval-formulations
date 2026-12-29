/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PivotBounds

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Ordered intervals of admissible bins on a partial description

A pivot may compare against global bin numbers. Outside its own interval
the answer is forced. Inside the interval any reply is allowed. The
inherited search range still meets the pivot's interval and the returned
bin belongs to it. Only the pivots retained in the partial description
enter the hypotheses.
-/

namespace IntervalSums.Anchor.Search.Requests

private theorem seek_range (f : ℕ → ℕ → Bool) {l h a b : ℕ}
    (hl : l ≤ h) (hi : l ≤ b ∧ a ≤ h)
    (ht : ∀ i < cost (l,h),
      let v := seek f l h i
      let j := (v.1+v.2)/2
      (j < a → f i j = false) ∧ (b ≤ j → f i j = true)) :
    a ≤ result f l h ∧ result f l h ≤ b := by
  have inv (i k : ℕ) (hik : i+k = cost (l,h)) :
      let v := seek f l h i
      v.1 ≤ b ∧ a ≤ v.2 ∧ v.2 - v.1 + 1 ≤ 2^k := by
    induction i generalizing k with
    | zero =>
      rw [zero_add] at hik
      rw [hik]
      exact ⟨hi.1,hi.2,Nat.le_pow_clog (by decide : 1 < 2) _⟩
    | succ i ih =>
      have hh := ih (k+1) (by omega)
      have he := ht i (by omega)
      have hw := seek_bounds f hl i
      simp only [seek,pow_succ] at hh he hw ⊢
      split_ifs with h1 h2
      · have : a ≤ ((seek f l h i).1 + (seek f l h i).2)/2 :=
          le_of_not_gt (fun hn => by rw [he.1 hn] at h2; contradiction)
        omega
      · have : ((seek f l h i).1 + (seek f l h i).2)/2 < b :=
          lt_of_not_ge (fun hn => h2 (he.2 hn))
        omega
      · have := Nat.two_pow_pos k
        omega
  have := inv (cost (l,h)) 0 rfl
  simp only [pow_zero] at this
  unfold result
  omega

variable {R : ℕ} (x : Requests) (m : ℕ) (f : Answers x.size R)

/-- For a partial execution it suffices to allocate the walks at this
pivot. No bound on all the other searches is necessary. -/
theorem guess_clip (i : Fin x.size) (y : ℕ) (hw : x.lengths 0 m f i ≤ R)
    (ht : ∀ r : Fin R, r.val < x.lengths 0 m f i →
      let j := x.midpoint 0 m f (i,r)
      f (i,r) j = true ↔ y ≤ j) :
    let v := x.spanAt 0 m f i
    x.guess m f i = max v.1 (min v.2 y) := by
  intro v
  have hl := (x.span_bounds m f i).1
  dsimp only [v]
  unfold guess
  dsimp only
  rw [result_eq _ (fun j => decide (y ≤ j))]
  · exact truthful _ (fun j hj hj' => by simp only [decide_eq_true_eq]; omega)
      (by omega) (Nat.le_pow_clog (by decide : 1 < 2) _)
  · intro k hk _ _
    have hkr : k < R := lt_of_lt_of_le hk hw
    simp only [extend, dif_pos i.isLt, dif_pos hkr]
    exact Bool.eq_iff_iff.mpr ((ht ⟨k,hkr⟩ hk).trans decide_eq_true_iff.symm)

/-- Even when the comparisons inside each interval are inconsistent,
global binary search returns a bin within the interval of its mark. -/
theorem window_bounds_on (S : Finset (Fin x.size)) (lo hi : Fin x.size → ℕ)
    (hc : ∀ i ∈ S, ∀ j, x.prior i j → j ∈ S)
    (hr : ∀ i ∈ S, lo i ≤ hi i ∧ hi i ≤ m)
    (hm : ∀ i ∈ S, ∀ j ∈ S, x.leftOf i j → lo i ≤ lo j ∧ hi i ≤ hi j)
    (hw : ∀ i ∈ S, x.lengths 0 m f i ≤ R)
    (ht : ∀ i ∈ S, ∀ r : Fin R, r.val < x.lengths 0 m f i →
      let j := x.midpoint 0 m f (i,r)
      (j < lo i → f (i,r) j = false) ∧ (hi i ≤ j → f (i,r) j = true))
    (i : Fin x.size) (hiS : i ∈ S) :
    let v := x.spanAt 0 m f i
    (lo i ≤ x.guess m f i ∧ x.guess m f i ≤ hi i) ∧ v.1 ≤ hi i ∧ lo i ≤ v.2 := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro v
    obtain ⟨h1,h2,h3,h4⟩ := x.span_bounds m f i
    obtain ⟨h5,h6⟩ := hr i hiS
    have hl : v.1 ≤ hi i := by
      rcases h3 with h3|⟨j,hj,hij,he⟩
      · exact h3.trans_le (Nat.zero_le _)
      · have hjS := hc i hiS j hj
        exact he.trans_le (((ih j (x.ancestor_lt hj) hjS).1.2).trans (hm j hjS i hiS hij).2)
    have hu : lo i ≤ v.2 := by
      rcases h4 with h4|⟨j,hj,hij,he⟩
      · exact (h5.trans h6).trans_eq h4.symm
      · have hjS := hc i hiS j hj
        exact ((hm i hiS j hjS hij).1.trans (ih j (x.ancestor_lt hj) hjS).1.1).trans_eq he.symm
    refine ⟨seek_range (extend f i) h1 ⟨hl,hu⟩ ?_,hl,hu⟩
    intro k hk _ _
    have hkr : k < R := lt_of_lt_of_le hk (hw i hiS)
    simp only [extend, dif_pos i.isLt, dif_pos hkr]
    exact ht i hiS ⟨k,hkr⟩ hk

end IntervalSums.Anchor.Search.Requests
