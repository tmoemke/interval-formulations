/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineGramWalk

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Recovering the state before any step of a comparison -/
namespace IntervalSums.Machine.Probes
open Comparison
set_option maxHeartbeats 600000

theorem trace_eq (h : ℕ) {T : ℕ} (f : Fin T → Outcomes) (s : State) (i : Fin T) :
    trace h (path f) s i =
      Comparison.current h (((List.ofFn f).take i.val).foldl (step h) s) := by
  induction T generalizing s with
  | zero => exact Fin.elim0 i
  | succ T ih =>
    rw [trace,List.ofFn_succ]
    cases i using Fin.cases with
    | zero => rw [Fin.cons_zero]; rfl
    | succ i =>
      rw [Fin.cons_succ,Fin.val_succ,List.take_succ_cons,List.foldl_cons]
      exact ih (fun i => f i.succ) _ i

theorem walk_eq (h : ℕ) {T : ℕ} (f : Fin T → Outcomes) (s : State) :
    walk h (path f) s = (List.ofFn f).foldl (step h) s := by
  induction T generalizing s with
  | zero => rfl
  | succ T ih =>
    rw [walk,List.ofFn_succ,List.foldl_cons]
    exact ih (fun i => f i.succ) _

variable {ι : Type} {R h T : ι → ℕ} {x : ι → Machine.Tape} {l : ι → List Outcomes}
    {f : (i : ι) → Fin (T i) → Outcomes} {a : (i : ι) → Fin (T i)}

def state (h : ℕ) (l : List Outcomes) (k : ℕ) := (l.take k).foldl (step h) []

theorem run_pt (hh : PT R x (fun i => ticks (h i))) (hl : PT R x (fun i => table triple (l i)))
    (hb : Bound R (fun i => 2^h i)) :
    PT R x (fun i => cell (Comparison.current (h i) ((l i).foldl (step (h i)) []))) := by
  let ix := fun j : StepIndex l => j.1
  let s := fun i k => Frame.encode (ticks (h i)) (table cell (state (h i) (l i) k))
  have valid (j : StepIndex l) : Valid (h j.1) (state (h j.1) (l j.1) j.2.val) :=
    fold_valid .root _
  have small : Short (fun j => R (ix j))
      (fun j => table cell (state (h j.1) (l j.1) j.2.val)) := by
    refine ((hl.size.count_bound.mul ((((hb.scale 2).inc 1).add hh.count_bound).scale 2
      |>.inc 1)).pull ix).mono ?_
    intro j
    apply (stack_size (valid j)).trans
    apply Nat.mul_le_mul_right
    refine (walk_length _ _ _).trans ?_
    simp only [List.length_take,List.length_nil,zero_add]
    exact Nat.min_le_right _ _
  have hs := Short.pair (hh.output.pull ix) small
  have v := PT.id (Short.pair hl.localInput.left.output hs)
  have st := step_pt v.right.left v.right.right v.left (hb.pull ix) valid
  have g := hl.fold s (hh.pair (PT.const hh.input [])) ((v.right.left.pair st).eq (by
    intro j
    simp only [ix,s,state,List.take_succ_eq_append_getElem j.2.isLt,List.foldl_append,
      List.foldl_cons,List.foldl_nil,record]))
  exact (stack_pt g.left g.right).left.eq (by intro i; simp [state])

theorem list_pt (hf : PT R x (fun i => Catalog.vec (fun _ => triple) (f i))) :
    PT R x (fun i => table triple (List.ofFn (f i))) :=
  hf.eq (by
    intro i
    rw [List.ofFn_eq_map]
    simp only [Catalog.vec,table,List.map_map,Function.comp_def])

theorem trace_pt (hh : PT R x (fun i => ticks (h i)))
    (hf : PT R x (fun i => Catalog.vec (fun _ => triple) (f i)))
    (ha : PT R x (fun i => ticks (a i).val)) (hb : Bound R (fun i => 2^h i)) :
    PT R x (fun i => cell (trace (h i) (path (f i)) [] (a i))) :=
  (run_pt hh ((list_pt hf).takeRows ha (fun i =>
    by rw [List.length_ofFn]; exact (a i).isLt.le)) hb).eq (fun i => by rw [trace_eq])

theorem final_pt (hh : PT R x (fun i => ticks (h i)))
    (hf : PT R x (fun i => Catalog.vec (fun _ => triple) (f i)))
    (hb : Bound R (fun i => 2^h i)) :
    PT R x (fun i => ticks (finalIndex (h i) (path (f i)))) :=
  (run_pt hh (list_pt hf) hb).left.eq (fun i => by rw [finalIndex,walk_eq])

end IntervalSums.Machine.Probes
