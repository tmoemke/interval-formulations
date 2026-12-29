/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramLeafPath
public import IntervalSums.ListCode
public import Mathlib.Data.Finset.Sort

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Checking subdivision counts by a sorted list

For a fixed finite set of cell boundaries the only information shared
between pivots is a monotone list of prefix lengths. A proposed list has
a pointwise test, and exactly one list passes on a monotone sequence.
-/
namespace IntervalSums.Anchor.Subdivision.Slice
open Classical Finset
noncomputable section

variable {n : ℕ} {z : ℕ → ℝ} {S : Finset ℝ}

/-- The shared state of a fixed batch of checks. -/
abbrev Guess (n : ℕ) (S : Finset ℝ) := ListCode.Lists S.card (n+1)

def below (n : ℕ) (z : ℕ → ℝ) (r : ℝ) : Fin (n+1) :=
  ⟨((range n).filter (fun j => z j < r)).card, Nat.lt_succ_of_le
    ((card_filter_le _ _).trans_eq (card_range _))⟩

theorem below_lt (hz : Monotone z) {j : ℕ} (hj : j < n) (r : ℝ) :
    z j < r ↔ j < (below n z r).val := by
  constructor
  · intro h
    have hs : range (j+1) ⊆ (range n).filter (fun i => z i < r) := by
      intro i hi
      have := mem_range.mp hi
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),(hz (show i ≤ j by omega)).trans_lt h⟩
    exact (card_range _).symm.le.trans (card_le_card hs)
  intro h
  by_contra hn
  have hs : (range n).filter (fun i => z i < r) ⊆ range j := by
    intro i hi
    exact mem_range.mpr (lt_of_not_ge (fun he => hn ((hz he).trans_lt (mem_filter.mp hi).2)))
  exact (not_le_of_gt h) ((card_le_card hs).trans_eq (card_range _))

def counts (n : ℕ) (z : ℕ → ℝ) (S : Finset ℝ) : Guess n S :=
  ⟨fun i => below n z (S.orderIsoOfFin rfl i).val,by
    intro i j h
    apply Fin.mk_le_mk.mpr
    have hh : (S.orderIsoOfFin rfl i).val ≤ (S.orderIsoOfFin rfl j).val :=
      (S.orderIsoOfFin rfl).monotone h
    apply card_le_card
    intro k hk
    exact mem_filter.mpr ⟨(mem_filter.mp hk).1,((mem_filter.mp hk).2).trans_le hh⟩⟩

def threshold (v : Guess n S) (r : ℝ) : ℕ :=
  if h : r ∈ S then (v.val ((S.orderIsoOfFin rfl).symm ⟨r,h⟩)).val else 0

def consistent (v : Guess n S) (j : ℕ) (t : ℝ) :=
  ∀ r ∈ S, t < r ↔ j < threshold v r

theorem threshold_counts {r : ℝ} (hr : r ∈ S) :
    threshold (counts n z S) r = (below n z r).val := by
  rw [threshold, dif_pos hr]
  change (below n z (S.orderIsoOfFin rfl ((S.orderIsoOfFin rfl).symm ⟨r,hr⟩)).val).val = _
  rw [OrderIso.apply_symm_apply]

theorem counts_iff (hz : Monotone z) (v : Guess n S) :
    (∀ j < n, consistent v j (z j)) ↔ v = counts n z S := by
  have hc : ∀ j < n, consistent (counts n z S) j (z j) :=
    fun j hj r hr => (below_lt hz hj r).trans (by rw [threshold_counts hr])
  refine ⟨fun ha => ?_, by rintro rfl; exact hc⟩
  apply Subtype.ext
  funext k
  apply Fin.ext
  let r := S.orderIsoOfFin rfl k
  have he (j : ℕ) (hj : j < n) :=
    (ha j hj r.val r.property).symm.trans (hc j hj r.val r.property)
  have ht (w : Guess n S) : threshold w r.val = (w.val k).val := by
    rw [threshold,dif_pos r.property]
    change (w.val ((S.orderIsoOfFin rfl).symm (S.orderIsoOfFin rfl k))).val = _
    rw [OrderIso.symm_apply_apply]
  simp only [ht] at he
  have := (v.val k).isLt
  have := ((counts n z S).val k).isLt
  by_contra hb
  obtain h|h := lt_or_gt_of_ne hb
  · exact lt_irrefl _ ((he _ (by omega : (v.val k).val < n)).mpr h)
  · exact lt_irrefl _ ((he _ (by omega : ((counts n z S).val k).val < n)).mp h)

def readCell (v : Guess n S) (c : Cell) :=
  Ico (threshold v c.lo) (threshold v (c.lo+c.width))

def edges (c : Cell) : Finset ℝ := {c.lo,c.lo+c.width}

theorem readCell_counts (n : ℕ) (hz : Monotone z) {c : Cell} (he : edges c ⊆ S) :
    readCell (counts n z S) c = enclosed n z c := by
  ext j
  have hl := he (show c.lo ∈ edges c by simp [edges])
  have hr := he (show c.lo+c.width ∈ edges c by simp [edges])
  rw [readCell,mem_Ico,threshold_counts hl,threshold_counts hr,mem_enclosed]
  by_cases hj : j < n
  · rw [and_iff_right hj,← not_lt,← below_lt hz hj,← below_lt hz hj,not_lt]
    rfl
  · have := (below n z (c.lo+c.width)).isLt
    simp [hj,show ¬ j < (below n z (c.lo+c.width)).val by omega]

end
end IntervalSums.Anchor.Subdivision.Slice
