/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineDistinctRows
public import IntervalSums.MachineGramSeeds

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The comparison walk on a stack of dyadic cells

Every reachable cell ends at or before the right endpoint of the
initial cell. Its start and level therefore fit the same width bound.
A rejected test pops one entry, including at the empty stack.
-/
namespace IntervalSums.Machine.Probes
open Comparison Words.Dimensions
set_option maxHeartbeats 500000

def cell (c : Cell) := Frame.encode (ticks c.start) (ticks c.level)
def triple (o : Outcomes) := Frame.encode [o.1] (Frame.encode [o.2.1] [o.2.2])

theorem level_le {h : ℕ} {s : State} (hs : Valid h s) : (Comparison.current h s).level ≤ h := by
  induction hs with
  | root => exact le_rfl
  | next hs b ih =>
    simp only [Comparison.current,List.headD_cons,Cell.child] at *
    split <;> first | exact ih | exact Nat.le_trans (Nat.sub_le _ _) ih

theorem stack_size {h : ℕ} {s : State} (hs : Valid h s) :
    (table cell s).length ≤ s.length * (2*(2*(2^h)+1+h)+1) := by
  apply Nat.le_trans (rows_bound _ (2*(2^h)+1+h) ?_)
  · simp
  intro t ht
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ht
  suffices c.start ≤ 2^h ∧ c.level ≤ h by
    rw [cell,Frame.length_encode]
    simp only [ticks,List.length_replicate]
    omega
  induction hs with
  | root => contradiction
  | @next s hs b ih =>
    rcases List.mem_cons.mp hc with he | he
    · have h' := hs.next b
      subst c
      exact ⟨(Nat.le_add_right _ _).trans h'.stop,level_le h'⟩
    exact ih he (List.mem_map_of_mem he)

theorem walk_length (h : ℕ) (l : List Outcomes) (s : State) :
    (l.foldl (step h) s).length ≤ s.length + l.length := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    have t := ih (step h s a)
    rw [List.foldl_cons,List.length_cons]
    have hs : (step h s a).length ≤ s.length + 1 := by
      unfold step
      split <;> simp
      omega
    omega

theorem fold_valid {h : ℕ} {s : State} (hs : Valid h s) (l : List Outcomes) :
    Valid h (l.foldl (step h) s) := by
  induction l generalizing s with
  | nil => exact hs
  | cons a l ih => exact ih (hs.step a)

variable {ι : Type} {R h : ι → ℕ} {x : ι → Machine.Tape} {s : ι → State}
    {a : ι → Outcomes} {b : ι → Bool} {c : ι → Cell}

theorem stack_pt (hh : PT R x (fun i => ticks (h i))) (hs : PT R x (fun i => table cell (s i))) :
    PT R x (fun i => Frame.encode (cell (Comparison.current (h i) (s i))) (table cell (s i).tail)) := by
  have t := hs.same (PT.const hs.input [])
  apply t.split
  · have u := hs.pull (fun j : {i // (table cell (s i) == []) = false} => j.val)
    apply u.eq
    intro j
    have ne := j.property
    cases hv : s j.val with
    | nil => simp [hv,table,rows] at ne
    | cons => rfl
  · have u := hh.pull (fun j : {i // (table cell (s i) == []) = true} => j.val)
    apply (((PT.const u.input []).pair u).pair (PT.const u.input [])).eq
    intro j
    have he := (beq_iff_eq.mp j.property)
    have hl := rows_length ((s j.val).map cell)
    change _ ≤ (table cell (s j.val)).length at hl
    rw [he,List.length_map,List.length_nil] at hl
    rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hl)]
    rfl

theorem child_pt (hc : PT R x (fun i => cell (c i))) (hb : PT R x (fun i => [b i]))
    (he : Bound R (fun i => 2^(c i).level)) :
    PT R x (fun i => cell ((c i).child (b i))) := by
  have z := hc.right.countNat.decNatEq (m := fun _ => 0) (PT.const hc.input _)
  have f := Words.Threshold.tick_sub hc.right (b := fun _ => 1) (PT.const hc.input _)
  have k := f.powTwo.ticksNat (he.mono (fun _ => Nat.pow_le_pow_right (by decide)
    (Nat.sub_le _ _)))
  have g := hb.ite (tick_add hc.left k) hc.left
  apply (z.ite hc (g.pair f)).eq
  intro i
  cases b i <;> by_cases ht : (c i).level = 0 <;> simp [cell,Cell.child,Cell.mid,ht]

theorem step_pt (hh : PT R x (fun i => ticks (h i))) (hs : PT R x (fun i => table cell (s i)))
    (ha : PT R x (fun i => triple (a i))) (he : Bound R (fun i => 2^h i))
    (hv : ∀ i, Valid (h i) (s i)) :
    PT R x (fun i => table cell (step (h i) (s i) (a i))) := by
  have t := stack_pt hh hs
  have f := child_pt t.left ha.right.right (he.mono (fun i =>
    Nat.pow_le_pow_right (by decide) (level_le (hv i))))
  apply (ha.left.ite (ha.right.left.ite t.right (f.pair hs)) t.right).eq
  intro i
  cases ha1 : (a i).1 <;> cases ha2 : (a i).2.1 <;> simp [step,table_cons,ha1,ha2]

end IntervalSums.Machine.Probes
