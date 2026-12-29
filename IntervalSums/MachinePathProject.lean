/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachinePathEdges
public import IntervalSums.MachineWordsLookup

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Returning a path in the original alphabet

Use the indices emitted by the solver to scan a table of labels.
The control reads one binary index at a time and appends the chosen
label to the output. Intermediate lengths are bounded by the original
index stream, the label table and the number of layers.
-/
namespace IntervalSums.Machine.Path.Project
open Enumerate (Input)

variable {G : Type} [DecidableEq G] (o : Input G)

def positions (l : List G) := l.flatMap fun e => field (o.data.idxOf e)

theorem drop_bound (l : List G) (k : Nat) :
    (positions o (l.drop k)).length ≤ (positions o l).length := by
  have he := congrArg (positions o) (List.take_append_drop k l)
  rw [positions,List.flatMap_append] at he
  have hh := congrArg List.length he
  rw [List.length_append] at hh
  unfold positions at hh ⊢
  omega

omit [DecidableEq G] in
theorem take_bound (e : G → Tape) (l : List G) (k : Nat) :
    (table e (l.take k)).length ≤ l.length * (2*(table e o.data).length+1) := by
  have h := rows_bound ((l.take k).map e) (table e o.data).length (by
    intro x hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
    exact entry_length _ (o.complete _))
  apply h.trans
  rw [List.length_map,List.length_take]
  exact Nat.mul_le_mul_right _ (Nat.min_le_right _ _)

def state (e : G → Tape) (l : List G) (k : Nat) :=
  Frame.encode (positions o (l.drop k)) (Frame.encode (table e o.data) (table e (l.take k)))

section
variable {ι : Type} {R n : ι → Nat} {x y : ι → Tape}
    {A : ι → Type} [∀ i, DecidableEq (A i)] {ord : (i : ι) → Input (A i)}
    {enc : (i : ι) → A i → Tape} {l : (i : ι) → List (A i)}

theorem project_pt (h : PT R x (fun i => positions (ord i) (l i)))
    (ha : PT R x (fun i => table (enc i) (ord i).data))
    (hn : PT R x (fun i => ticks (l i).length)) :
    PT R x (fun i => table (enc i) (l i)) := by
  let idx := fun j : StepIndex l => j.1
  let s := fun i k => state (ord i) (enc i) (l i) k
  have init : PT R x (fun i => s i 0) := by
    simpa only [s,state,List.drop_zero,List.take_zero,table_nil] using
      h.pair (ha.pair (PT.const h.input []))
  have hs : Short (fun j => R (idx j)) (fun j => s (idx j) j.2.val) :=
    Short.pair ((h.output.pull idx).mono (fun j => drop_bound _ _ _))
      (Short.pair (ha.output.pull idx) (((hn.count_bound.mul ((ha.output.scale 2).inc 1)).pull idx).mono
        (fun j => take_bound _ _ _ _)))
  have st := PT.id hs
  unfold s state at st
  have hr := st.left.eq (z := fun j =>
    field ((ord (idx j)).data.idxOf (Machine.record l j)) ++
      positions (ord (idx j)) ((l (idx j)).drop (j.2.val+1))) (by
    intro j
    rw [List.drop_eq_getElem_cons j.2.isLt]
    rfl)
  have he := hr.firstNat.ticksNat
    ((ha.size.count_bound.pull idx).mono (fun j => List.idxOf_le_length))
  have name := st.right.left.nth he (fun j => List.getElem?_idxOf ((ord (idx j)).complete _))
  have next := hr.afterNat.pair (st.right.left.pair (st.right.right.append
    (name.pair (PT.const st.input []))))
  have res := hn.iter s init (next.eq (by
    intro j
    simp only [s,state,List.take_succ_eq_append_getElem j.2.isLt,table_append,idx]
    rfl))
  unfold s state at res
  exact res.right.right.eq (by intro i;rw [List.take_length])

theorem strip (h : PT R x (fun i => true :: y i)) : PT R x y := by
  apply h.comp
  exact ⟨h.output,SumProgram.rev (SumProgram.single .pop),_,Bound.const R 1,
    fun i => (SumProgram.drop true [] _).rev⟩

theorem path_pt {p : (i : ι) → Fin (n i) → A i}
    (h : PT R x (fun i => Solve.answer (ord i) (p i)))
    (ha : PT R x (fun i => table (enc i) (ord i).data))
    (hn : PT R x (fun i => ticks (n i))) :
    PT R x (fun i => table (enc i) (List.ofFn (p i))) := by
  unfold Solve.answer at h
  apply project_pt _ ha (hn.eq (by intro;rw [List.length_ofFn]))
  apply (strip h).eq
  intro i
  have he := List.map_ofFn (f := p i) (g := fun e => (ord i).data.idxOf e)
  change List.flatMap field (List.ofFn ((fun e => (ord i).data.idxOf e) ∘ p i)) = _
  rw [← he,List.flatMap_map]
  rfl

end
end IntervalSums.Machine.Path.Project
