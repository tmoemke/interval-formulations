/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineRatPT
public import IntervalSums.MachineTabulatePT
public import IntervalSums.MachineDotWidth

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Sums of variable-length tables of signed rationals

The accumulator after k steps is the sum of the first k entries. Its
width is bounded by the space already used to encode the table. The
machine does not need an a priori bound on the rational partial sums.
-/

namespace IntervalSums.Machine
open Dot

theorem width_sum (l : List Rat) :
    width l.sum ≤ (table ratField l).length + 1 := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    rw [List.sum_cons,table_cons,Frame.length_encode]
    have := encoded_lower a
    have := width_add a l.sum
    omega

theorem table_take {α : Type} (e : α → Tape) (l : List α) (j : Nat) :
    (table e (l.take j)).length ≤ (table e l).length := by
  have h := congrArg (fun t => (table e t).length) (List.take_append_drop j l)
  simp only [table_append,List.length_append] at h
  omega


variable {ι : Type} {R : ι → Nat} {x : ι → Tape} {l : ι → List Rat}

theorem PT.sumRat (h : PT R x (fun i => table ratField (l i))) :
    PT R x (fun i => ratField (l i).sum) := by
  let s := fun i k => ratField ((l i).take k).sum
  have init : PT R x (fun i => s i 0) := by
    simpa only [s,List.take_zero,List.sum_nil] using PT.const h.input (ratField 0)
  have hc := h.output.pull (fun j : StepIndex l => j.1)
  have ha : Short (fun j : StepIndex l => R j.1) (fun j => s j.1 j.2.val) := by
    refine (((hc.inc 1).scale 4).inc 3).mono (fun j => ?_)
    have hw := width_sum ((l j.1).take j.2.val)
    have hl := table_take ratField (l j.1) j.2.val
    unfold s
    exact Nat.le_trans (encoded_upper _) (by dsimp only; omega)
  have hb : Short (fun j : StepIndex l => R j.1) (fun j => ratField (record l j)) := by
    refine hc.mono (fun j => ?_)
    have hl := table_drop ratField (l j.1) j.2.val
    rw [List.drop_eq_getElem_cons j.2.isLt,table_cons,Frame.length_encode] at hl
    dsimp only [record]
    omega
  have z := PT.id (hb.pair ha)
  have r := z.right.addRat z.left
  have hs := h.fold s init (r.eq (fun j => by
    simp only [s,List.take_succ_eq_append_getElem j.2.isLt,List.sum_append,
      List.sum_singleton,record]))
  exact hs.eq (fun i => by simp only [s,List.take_length])


variable {A : ι → Type} {v : (i : ι) → List (A i)} {enc : (i : ι) → A i → Tape}

theorem PT.sumMapRat (h : PT R x (fun i => table (enc i) (v i)))
    (f : (i : ι) → A i → Rat)
    (body : PT (fun j : StepIndex v => R j.1)
      (fun j => Frame.encode (enc j.1 (record v j)) (x j.1))
      (fun j => ratField (f j.1 (record v j)))) :
    PT R x (fun i => ratField ((v i).map (f i)).sum) := by
  apply PT.sumRat
  apply (h.tabulate (fun i a => ratField (f i a)) body).eq
  intro i
  rw [table,table,List.map_map]
  rfl

theorem PT.dotRat {pairs : ι → List (Rat × Rat)}
    (h : PT R x (fun i => table (fun p => Frame.encode (ratField p.1) (ratField p.2))
      (pairs i))) : PT R x (fun i => ratField (Dot.dot (pairs i))) := by
  have z := h.localInput.left
  exact h.sumMapRat (fun _ p => p.1*p.2) (z.left.mulRat z.right)

end IntervalSums.Machine
