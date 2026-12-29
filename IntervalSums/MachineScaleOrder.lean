/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineRightFold
public import IntervalSums.MachineRatPT
public import IntervalSums.RationalScale

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Ordering and deduplicating the query scales

Each insertion retains exactly the strictly smaller entries and the strictly
larger entries. This realizes the sorted finite set even with repeated scales.
-/
namespace IntervalSums.Machine
open Scale.Rational

theorem ScalePT.ordered_cons (a : ℚ) (l : List ℚ) :
    ordered (a :: l) = (ordered l).filter (fun b => decide (b < a)) ++
      a :: (ordered l).filter (fun b => decide (a < b)) := by
  have hp : (ordered l).Pairwise (· < ·) := l.toFinset.sortedLT_sort.pairwise
  apply (a :: l).toFinset.sortedLT_sort.eq_of_mem_iff
  · apply List.Pairwise.sortedLT
    rw [List.pairwise_append,List.pairwise_cons]
    refine ⟨hp.filter _,⟨?_,hp.filter _⟩,?_⟩
    · intro b hb
      exact of_decide_eq_true (List.mem_filter.mp hb).2
    · intro b hb c hc
      have hba : b < a := of_decide_eq_true (List.mem_filter.mp hb).2
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hba
      · exact lt_trans hba (of_decide_eq_true (List.mem_filter.mp hc).2)
  · intro b
    simp only [ordered,Finset.mem_sort,List.mem_toFinset,List.mem_cons,List.mem_append,
      List.mem_filter,decide_eq_true_eq]
    rcases lt_trichotomy b a with h | h | h
    · simp [h,h.ne,not_lt.mpr h.le]
    · simp [h]
    · simp [h,h.ne',not_lt.mpr h.le]

variable {ι : Type} {R : ι → ℕ} {x : ι → Tape} {l : ι → List ℚ}

theorem PT.orderedRat (h : PT R x (fun i => table ratField (l i))) :
    PT R x (fun i => table ratField (ordered (l i))) := by
  let s := fun (_ : ι) (ys : List ℚ) => table ratField (ordered ys)
  have init : PT R x (fun i => s i []) := by
    simpa [s,ordered] using PT.const h.input []
  apply h.foldRight s init
  have hs : Short (fun j : Back l => R j.1)
      (fun j => table ratField (ordered (suffix l j))) := by
    apply Short.subtable h.suffixShort
    · intro j a ha
      simpa [ordered] using ha
    · intro j
      simp only [ordered,Finset.length_sort]
      exact List.toFinset_card_le _
  have z := PT.id (h.reverseTable.localInput.left.output.pair hs)
  have u := z.right.localInput
  have pre := z.right.filterRows (fun j b => decide (b < current l j)) (u.left.ltRat u.right.left)
  have post := z.right.filterRows (fun j b => decide (current l j < b)) (u.right.left.ltRat u.left)
  exact (pre.append (z.left.pair post)).eq (fun j => by
    simp only [s,current,ScalePT.ordered_cons,table_append,table_cons])

end IntervalSums.Machine
