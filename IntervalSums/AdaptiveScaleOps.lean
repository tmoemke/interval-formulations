/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AdaptiveScaleSparse
public import IntervalSums.MachineWordsLists
public import IntervalSums.MachineRatPTDyadic
public import IntervalSums.MachineRatPTSum
public import IntervalSums.MachineProductPT

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Four-tape subroutines for sparse lengths, queries and weighted counts
-/
namespace IntervalSums.AdaptiveScale
open Machine

variable {ι : Type} {R n m a j : ι → ℕ} {x : ι → Tape} {l : ι → List ℕ}

private theorem longest_mem (c : List ℕ) (u : ℕ) :
    c.foldl max u = u ∨ c.foldl max u ∈ c := by
  induction c generalizing u with
  | nil => exact Or.inl rfl
  | cons a c ih =>
    rw [List.foldl_cons]
    rcases ih (max u a) with h|h
    · rw [h,max_def]
      split
      · exact Or.inr List.mem_cons_self
      · exact Or.inl rfl
    · exact Or.inr (List.mem_cons_of_mem _ h)

theorem longest_pt (hl : PT R x (fun i => table field (l i))) :
    PT R x (fun i => field (longest (l i))) := by
  let s := fun i k => field (longest ((l i).take k))
  have init : PT R x (fun i => s i 0) := by
    simpa only [s,List.take_zero] using PT.const hl.input (field (longest []))
  have hb : Short (fun v : StepIndex l => R v.1) (fun v => s v.1 v.2.val) := by
    apply ((hl.output.pull (fun v : StepIndex l => v.1)).inc (field 0).length).mono
    intro v
    dsimp only [s,longest]
    rcases longest_mem ((l v.1).take v.2.val) 0 with he|he
    · rw [he]; exact Nat.le_add_left _ _
    · exact (entry_length field (List.mem_of_mem_take he)).trans (Nat.le_add_right _ _)
  have z := PT.id (hl.localInput.left.output.pair hb)
  unfold s longest at z
  have t := hl.fold s init ((z.right.maxNat z.left).eq (fun v => by
    simp only [s,longest,List.take_succ_eq_append_getElem v.2.isLt,List.foldl_append,
      List.foldl_cons,List.foldl_nil,record]))
  exact t.eq fun i => by simp only [s,List.take_length]

theorem read_pt (hl : PT R x (fun i => table field (l i)))
    (hj : PT R x (fun i => field (j i))) :
    PT R x (fun i => field (read (l i) (j i))) := by
  have z := hl.localInput
  have h := z.right.comp (hj.pull (fun v : StepIndex l => v.1))
  exact (hl.filterTable (fun i r => decide (j i < r)) (h.ltNat z.left)).size.countNat

theorem clip_pt (hl : PT R x (fun i => table field (l i)))
    (ha : PT R x (fun i => field (a i))) (hn : PT R x (fun i => field (n i))) :
    PT R x (fun i => table field (clip (a i) (n i) (l i))) := by
  have z := hl.localInput
  have h := z.right.comp ((ha.pair hn).pull (fun v : StepIndex l => v.1))
  exact hl.mapTable (fun i r => min (n i) (r-a i)) (h.right.minNat (z.left.subNat h.left))

theorem slice_pt {c : ι → Code} (hc : PT R x (fun i => (c i).tape))
    (ha : PT R x (fun i => field (a i))) (hm : PT R x (fun i => field (m i)))
    (hn : PT R x (fun i => field (n i))) :
    PT R x (fun i => ((c i).slice (a i) (m i) (n i)).tape) := by
  unfold Code.tape sequence at hc
  exact (clip_pt hc.left ha hm).pair (clip_pt hc.right (hn.subNat (ha.addNat hm)) hm)

def counted (p : ℕ × ℕ) : Tape := Frame.encode (field p.1) (field p.2)
def weighted (p : ℕ × ℚ) : Tape := Frame.encode (field p.1) (ratField p.2)

theorem mass_pt {s : ι → List (ℕ × ℚ)} (hs : PT R x (fun i => table weighted (s i)))
    (hj : PT R x (fun i => field (j i))) :
    PT R x (fun i => ratField (mass (s i) (j i))) := by
  have z := hs.localInput
  have h := z.right.comp (hj.pull (fun v : StepIndex s => v.1))
  have u := z.left
  unfold weighted at u
  apply hs.sumMapRat (fun i p => if j i < p.1 then p.2 else 0)
  apply ((h.ltNat u.left).ite u.right (PT.const h.input (ratField 0))).eq
  intro v
  by_cases hv : j v.1 < (record s v).1 <;> simp [hv]

theorem mass_nat_pt {s : ι → List (ℕ × ℕ)} (hs : PT R x (fun i => table counted (s i)))
    (hj : PT R x (fun i => field (j i))) :
    PT R x (fun i => ratField (mass (s i) (j i) : ℕ)) := by
  have z := hs.localInput
  have h := z.right.comp (hj.pull (fun v : StepIndex s => v.1))
  have u := z.left
  unfold counted at u
  have step := (h.ltNat u.left).ite u.right.natRat (PT.const h.input (ratField 0))
  apply (hs.sumMapRat (fun i p => if j i < p.1 then (p.2:ℚ) else 0)
    (step.eq (by
      intro v
      by_cases hv : j v.1 < (record s v).1 <;> simp [hv]))).eq
  intro i
  simp [mass,Nat.cast_list_sum,List.map_map,Function.comp_def]

def Side.tape (v : Side) := Frame.encode (sequence v.old)
  (Frame.encode (table counted v.counts) (table weighted v.extra))

theorem lengths_pt {v : ι → Side} (h : PT R x (fun i => (v i).tape)) :
    PT R x (fun i => table field (v i).lengths) := by
  unfold Side.tape sequence at h
  have u := h.right.left.localInput.left
  have w := h.right.right.localInput.left
  unfold counted at u
  unfold weighted at w
  have c := h.right.left.mapTable (f := field) (fun _ p => p.1) u.left
  have d := h.right.right.mapTable (f := field) (fun _ p => p.1) w.left
  apply (h.left.append (c.append d)).eq
  intro i
  simp only [Side.lengths,table_append]

theorem cuts_pt {v : ι → Side} (h : PT R x (fun i => (v i).tape))
    (hn : PT R x (fun i => field (n i))) :
    PT R x (fun i => table field ((v i).cuts (n i))) := by
  have hl := lengths_pt h
  have z := hl.localInput
  have u := z.right.comp (hn.pull (fun w : StepIndex (fun i => (v i).lengths) => w.1))
  exact hn.pair (hl.mapTable (f := field) (fun i => min (n i)) (u.minNat z.left))

variable {L δ s t : ι → ℚ} {v : ι → Side}

theorem value_pt (h : PT R x (fun i => (v i).tape))
    (hl : PT R x (fun i => ratField (L i))) (hd : PT R x (fun i => ratField (δ i)))
    (hs : PT R x (fun i => ratField (s i))) (ht : PT R x (fun i => ratField (t i)))
    (hj : PT R x (fun i => field (j i))) :
    PT R x (fun i => field ((v i).value (L i) (δ i) (s i) (t i) (j i))) := by
  unfold Side.tape sequence at h
  have p := (read_pt h.left hj).natRat
  have q := mass_nat_pt h.right.left hj
  have a := mass_pt h.right.right hj
  exact ((((hd.mulRat hs).mulRat p).addRat ((hs.divRat hl).mulRat q)).addRat a
    |>.divRat (hd.mulRat ht)).ceilRat

end IntervalSums.AdaptiveScale
