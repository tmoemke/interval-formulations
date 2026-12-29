/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineNamedTensor
public import IntervalSums.MachineAllGram

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# From named reader entries to the two coefficient blocks

One machine serves all grammars, all automata, and all injective choices
of names for the entries of the joint table.
-/
namespace IntervalSums.Machine.Named
open Signed Signed.Gram Flow Flow.TreeGram
open Enumerate (Input)
open AllGram (Index place)
open SumProgram
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 800000

variable {S T C D : Type} [Fintype S] [Fintype T] [DecidableEq S]
    (G : System S T)
    {Q : Signed.Fields C D → Type} [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]
    (A : ∀ i, Automaton T (Q i)) (ts : Input T) (ss : Input S)
    (qs : ∀ i j, Input (Q i × Q j)) (keys : List (Signed.Fields C D))

def update : Index S Q → List (Raw (Index S Q))
  | ⟨i,j,s,q⟩ => source G (A i) (A j) (place i j) (qs i j) ts s q

variable [DecidablePred G.root] [DecidableEq C] [DecidableEq D]
    (o : Input (Index S Q)) (e : Index S Q → Tape) (he : Function.Injective e)

def plan : Plan where
  names := o.data.map e
  updates := o.data.map (fun v => (update G A ts qs v).map (name e))
  roots := keys.flatMap fun i => keys.map fun j =>
    last e G (A j) (A i) (place j i) (qs j i) ss
  rounds := Fintype.card S
  dimension := keys.length

include he in
omit [Fintype T] [∀ i, Fintype (Q i)] in
theorem plan_update :
    (plan G A ts ss qs keys o e).update =
      Script.bits o (Schedule.step o (AllGram.jobs G A ts qs)) := by
  simp only [plan,Plan.update,List.flatMap_map,Schedule.step,bits_flat]
  apply congrArg (fun f => o.data.flatMap f)
  funext v
  obtain ⟨i,j,s,q⟩ := v
  rw [update, AllGram.jobs, ← combine_source, bits_row o e he]

include he in
omit [Fintype T] [∀ i, Fintype (Q i)] in
theorem plan_finish :
    (plan G A ts ss qs keys o e).finish =
      Script.bits o (AllGram.finish G A ss qs keys) := by
  simp only [plan,Plan.finish,List.flatMap_assoc,List.flatMap_map,AllGram.finish,
    bits_app,bits_emit,bits_flat,bits_root o e he,countCode]

include he in
omit [Fintype T] [∀ i, Fintype (Q i)] in
theorem plan_input :
    (plan G A ts ss qs keys o e).compiled = AllGram.input G A ts ss qs keys o := by
  rw [Plan.compiled,plan_update G A ts ss qs keys o e he,plan_finish G A ts ss qs keys o e he]
  simp only [Plan.initial,plan,List.flatMap_map,AllGram.input,Schedule.input,
    Script.data,Lookup.cells,Load.input,Iterate.input,Script.preamble]

include he in
theorem evaluate {w : Nat} (hw : AllGram.Width G A w) (hn : keys.Nodup) :
    let a := plan G A ts ss qs keys o e
    Runs Schedule.program (a.allowance w) a.compiled []
      (Blocks.encode keys (Signed.Gram.row (treeMatrix G A))) [] := by
  intro a
  change Runs _ ((plan G A ts ss qs keys o e).allowance w)
    (plan G A ts ss qs keys o e).compiled _ _ _
  rw [Plan.allowance,plan_update G A ts ss qs keys o e he,plan_finish G A ts ss qs keys o e he,
    plan_input G A ts ss qs keys o e he]
  have h := Schedule.run o (AllGram.jobs G A ts qs) (AllGram.finish G A ss qs keys)
    (AllGram.value G A) (Fintype.card S) (o.data.length * (4*w+7))
    (fun k _ => AllGram.next G A ts qs k) (fun k _ => AllGram.stored_of_width G A o hw k)
    keys.length (GramDot.operands G A ss qs keys) (GramDot.count_operands ..)
    (AllGram.finish_eq G A ss qs keys)
  rw [AllGram.initial, RootSums.output, GramDot.values, Blocks.generated keys _ hn] at h
  simp only [plan,List.length_map]
  exact h

/-- The same control and exponent work for all instance sizes, all
readers, all name lengths and every intermediate-width certificate. -/
theorem tapes :
    ∃ (p : Prog) (d : Nat), ∀ {S T C D : Type} [Fintype S] [Fintype T]
      [DecidableEq S] (G : System S T) [DecidablePred G.root]
      {Q : Signed.Fields C D → Type} [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]
      (A : ∀ i, Automaton T (Q i)) (ts : Input T) (ss : Input S)
      (qs : ∀ i j, Input (Q i × Q j)) (keys : List (Signed.Fields C D))
      [DecidableEq C] [DecidableEq D] (o : Input (Index S Q)) (e : Index S Q → Tape),
      Function.Injective e → ∀ w, AllGram.Width G A w → keys.Nodup →
        let x := (plan G A ts ss qs keys o e).input
        Assemble.Computes p (2*(x.length+w+2)^d) x
          (Blocks.encode keys (Signed.Gram.row (treeMatrix G A))) := by
  obtain ⟨p,d,h⟩ := Plan.uniform
  refine ⟨p,d,?_⟩
  intro S T C D _ _ _ G _ Q _ _ A ts ss qs keys _ _ o e he w hw hn
  exact Assemble.realize (h _ _ _ (evaluate G A ts ss qs keys o e he hw hn))

end IntervalSums.Machine.Named
