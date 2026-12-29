/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.SharedBudget
public import IntervalSums.PivotSchedule
public import IntervalSums.ComparisonSearch

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Binary searches with one seed for a whole pivot tree

The LP stores no bin boundaries. After choosing them, feed each search
the result of the comparison at its current midpoint. The comparison
reads only its own row of replies. The length bound is uniform even
over transcripts of zero mass.
-/

namespace IntervalSums.Comparison.Pivot
open Finset Batch Anchor.Search Requests
noncomputable section

variable {m d U R a b s : ℕ} {hU : 0 < U}

abbrev Replies (P R U : ℕ) := TranscriptAnswers (Budget.Name P R) (steps U)

variable (x : Requests) (B : Bins d m) (t : Seed U hU)

def feedback (z : Replies x.size R U) : Answers x.size R :=
  fun i j => less t (B.cut (j+1)) (scriptOracle (fun k => z (i,k)))

theorem feedback_congr {z w : Replies x.size R U} (i : Budget.Name x.size R)
    (he : ∀ k, z (i,k) = w (i,k)) :
    feedback x B t z i = feedback x B t w i := by
  funext k
  simp only [feedback,he]

/-- Search each inherited inclusive range from bin zero to bin m, using
the same random tape at every pivot. -/
def cut (hm : x.height ≤ a) (hh : m ≤ 2^a) (hs : x.ends ≤ s) (hs' : 0 < s)
    (hb : 2^a ≤ s*2^b) :
    Budget.Cut x.size (s*(b+2)^2) (prime U hU) (steps U) d where
  before := x.before
  rank := x.rank
  decrease := x.before_lt
  tapes _ := t
  choose z i := B.cut (x.midpoint 0 m (feedback x B t z) i + 1)
  earlier := by
    intro i z w he
    rw [x.midpoint_past 0 m _ (feedback x B t w) i
      (fun j hj => feedback_congr x B t j (he j hj))]
  lengths z := x.lengths 0 m (feedback x B t z)
  budget z := x.lengths_bound _ hm (Nat.zero_le m) (by simpa using hh) hs hs' hb
  past := by
    intro i z w he
    exact x.lengths_past _ _ _ _ i.1 (fun j hj r =>
      feedback_congr x B t (j,r) (he (j,r) (Or.inl hj)))

/-- An edge retaining a pivot and all its ancestors can expose their
entire transcripts before reading the other branches. -/
theorem kept (hm : x.height ≤ a) (hh : m ≤ 2^a) (hs : x.ends ≤ s) (hs' : 0 < s)
    (hb : 2^a ≤ s*2^b) (S : Finset (Fin x.size)) (closed : ∀ i ∈ S, ∀ j, x.prior i j → j ∈ S) :
    (cut x B t hm hh hs hs' hb).Kept (S ×ˢ univ) := by
  intro i hi j hj
  refine mem_product.mpr ⟨?_,mem_univ _⟩
  have he := (mem_product.mp hi).1
  rcases hj with hj|⟨hj,_⟩
  · exact closed _ he _ hj
  rwa [hj]

/-- Combined cost of the pivot names, unary walk allocation and actual
comparison records for one retained description. -/
theorem cost_bound (hm : x.height ≤ a) (hs : x.ends ≤ s) (hs' : 0 < s)
    (hq : s ≤ 2^a) (h T : ℕ) :
    let b := a - Nat.log 2 s
    let R := s*(b+2)^2
    ∃ L, (Budget.records x.size R h T).card ≤ 2^L ∧
        L^3 ≤ (64 * (38+37) * (T+1)) ^ 3 * s * (2^a)^2 := by
  intro b R
  have h1 := ratio_index hs' hq
  have h2 := x.length_le hm (le_refl 0) hs hs' h1.1
  rw [x.output_size] at h2
  have h3 := Anchor.Search.budget T 37 h1.2 h2 R le_rfl
  refine ⟨_, Budget.records_card .., le_trans (Nat.pow_le_pow_left ?_ _) h3⟩
  unfold Anchor.Description.bits
  nlinarith

end
end IntervalSums.Comparison.Pivot
