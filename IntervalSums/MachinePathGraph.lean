/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachinePathLayout

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Compiling the expanded counter graph

The compiler uses the original arc order, names, and increments
and a uniform subroutine for one local signed reward. Every pair of
endpoint states occurs in the enumeration. The test in the generated
record determines whether the ordered path machine can use it.
-/
namespace IntervalSums.Machine.Path.Counter
open CutLocal

variable {ι : Type} {R N B n : ι → Nat} {x : ι → Tape}
    {C G V : ι → Type} [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    (a : (i : ι) → Layout (V i) (G i) (C i) (N i) (B i) (n i))

theorem entry_pt {j : (i : ι) → Fin (n i+1)}
    {e : (i : ι) → Edge (G i) (C i) (N i) (B i)}
    (h : PT R x (fun i => (a i).input))
    (hj : PT R x (fun i => ticks (j i).val))
    (he : PT R x (fun i => edgeName (a i).edge (a i).cs.data (e i)))
    (hw : PT R x (fun i => ratField ((a i).reward (j i) (e i)))) :
    PT R x (fun i => ((a i).plan.stage (j i)).entry (e i)) := by
  unfold Layout.input at h
  have hc := h.left
  unfold Layout.coords at hc
  have hp := h.right.left
  unfold Layout.endpoints at hp
  have hf := h.right.right
  unfold Layout.checks at hf
  have hd := hf.nth (v := j) hj (fun i => by
    rw [List.getElem?_eq_getElem (by rw [List.length_finRange];exact (j i).isLt),
      List.getElem_finRange]
    rfl)
  have f := fun i g h => @(a i).edge_inj g (e i).1 h
  have hg := fun i => (a i).gs.nodup
  have hm := fun i => (a i).gs.complete (e i).1
  have z := he
  unfold edgeName at z
  have endpoints := hp.lookup z.left f hg hm
  have info := hd.lookup z.left f hg hm
  have hv := valid_pt (cs := fun i => (a i).cs)
    (inc := fun i k => (a i).inc k (e i).1) (fun i => (a i).key_inj)
    hc z.right.left z.right.right hj info.right
  have ht := info.left.ite hv (PT.const h.input [false])
  have ht' := ht.eq (z := fun i => [(a i).plan.allow (j i) (e i)]) (by
    intro i
    change (if (a i).check (j i) (e i).1 then _ else _) = [_ && _]
    cases (a i).check (j i) (e i).1 <;> rfl)
  exact he.pair ((endpoints.left.pair z.right.left).pair
    ((endpoints.right.pair z.right.right).pair (ht'.pair hw)))

theorem stage_pt (h : PT R x (fun i => (a i).input))
    (he : PT R x (fun i => (a i).edges)) (hr : Local a R x)
    {j : (i : ι) → Fin (n i+1)}
    (hj : PT R x (fun i => ticks (j i).val)) :
    PT R x (fun i => ((a i).plan.stage (j i)).input) := by
  let idx := fun v : StepIndex (fun i => (a i).names.order.data) => v.1
  unfold Layout.edges at he
  have z := he.localInput
  have time := z.right.comp (hj.pull idx)
  have w := hr idx (fun v => j (idx v)) _ z.right time z.left
  have body := entry_pt (fun v => a (idx v)) (z.right.comp (h.pull idx)) time z.left w
  exact he.tabulate _ body

theorem reverse_length {A : Type} (e : A → Tape) (l : List A) :
    (table e l.reverse).length = (table e l).length := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    rw [List.reverse_cons,table_append,List.length_append,ih,table_cons,table_nil,table_cons,
      Frame.length_encode,Frame.length_encode,List.length_nil]
    omega

theorem reverse_table {A : ι → Type} {e : (i : ι) → A i → Tape}
    {l : (i : ι) → List (A i)} (h : PT R x (fun i => table (e i) (l i))) :
    PT R x (fun i => table (e i) (l i).reverse) := by
  let s := fun i k => table (e i) ((l i).take k).reverse
  have hs : Short (fun v : StepIndex l => R v.1) (fun v => s v.1 v.2.val) := by
    refine (h.output.pull (fun v : StepIndex l => v.1)).mono ?_
    intro v
    simp only [s,reverse_length]
    have hu := congrArg (fun t => (table (e v.1) t).length)
      (List.take_append_drop v.2.val (l v.1))
    simp only [table_append,List.length_append] at hu
    omega
  have init : PT R x (fun i => s i 0) := (PT.const h.input []).eq (fun _ => by simp [s])
  have z := PT.id (h.localInput.left.output.pair hs)
  have out := h.fold s init (z.eq (by
    intro v
    simp only [s,Machine.record,List.take_succ_eq_append_getElem v.2.isLt,List.reverse_append,
      List.reverse_singleton,List.singleton_append,table_cons]))
  exact out.eq (fun i => by simp only [s,List.take_length])

omit [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] in
theorem num_pt (h : PT R x (fun i => (a i).input)) :
    PT R x (fun i => ticks (n i+1)) := by
  unfold Layout.input at h
  have z := h.right.right
  unfold Layout.checks at z
  exact z.size.eq (by intro i;rw [List.length_finRange])

omit [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] in
theorem base_edges (h : PT R x (fun i => (a i).input)) :
    PT R x (fun i => table (a i).edge (a i).gs.data) := by
  unfold Layout.input at h
  have z := h.right.left
  unfold Layout.endpoints assoc at z
  exact z.tabulate _ z.localInput.left.left

theorem rest_pt (h : PT R x (fun i => (a i).input))
    (he : PT R x (fun i => (a i).edges)) (hr : Local a R x) :
    PT R x (fun i => table Compile.Stage.input (a i).plan.rest) := by
  have hn := num_pt a h
  have hk : PT R x (fun i => ticks (n i)) := by
    apply hn.comp
    refine ⟨hn.output,SumProgram.rev (SumProgram.single .pop),_,Bound.const R 1,fun i => ?_⟩
    rw [ticks,List.replicate_succ]
    exact (SumProgram.drop false [] _).rev
  have hl := reverse_table (range_fin_pt ticks (Words.Lists.range_pt hk))
  let idx := fun v : StepIndex (fun i => (List.finRange (n i)).reverse) => v.1
  let pos := fun v => (Machine.record (fun i => (List.finRange (n i)).reverse) v).succ
  have z := hl.localInput
  have hp : PT (fun v => R (idx v)) _ (fun v => ticks (pos v).val) :=
    (z.left.append (PT.const z.input (ticks 1))).eq (fun v => ticks_append _ _)
  have g : Local (fun v => a (idx v)) (R ∘ idx)
      (fun v => Frame.encode (ticks (Machine.record (fun i => (List.finRange (n i)).reverse) v).val)
        (x (idx v))) := by
    intro κ ix y j e base time edge
    exact hr (idx ∘ ix) j e (base.comp (z.right.pull ix)) time edge
  have hs := stage_pt (fun v => a (idx v)) (z.right.comp (h.pull idx))
    (z.right.comp (he.pull idx)) g hp
  have out := hl.tabulate (fun i j => ((a i).plan.stage j.succ).input) hs
  apply out.eq
  intro i
  simp only [Compile.Plan.rest,table,List.map_reverse,List.map_ofFn,List.finRange,
    Function.comp_def]

variable [∀ i, Nonempty (C i)]
theorem graph_pt (h : PT R x (fun i => (a i).input))
    (hN : PT R x (fun i => field (N i))) (hB : PT R x (fun i => field (B i)))
    (hb : Bound R (fun i => count (N i) (B i) (a i).cs.data.length)) (hr : Local a R x) :
    PT R x (fun i => (a i).plan.input) := by
  have hcs := h
  unfold Layout.input at hcs
  have hc := hcs.left
  unfold Layout.coords at hc
  have he : PT R x (fun i => (a i).edges) := edges_from_bits (cs := fun i => (a i).cs)
    (gs := fun i => (a i).gs) hN hB hc.size hb (base_edges a h)
  have hi := stage_pt a h he hr (j := fun _ => 0) (PT.const h.input [])
  exact hi.pair (rest_pt a h he hr)

variable [∀ i, DecidableEq (G i)]
omit [∀ i, Nonempty (C i)] in
theorem project_pt (h : PT R x (fun i => (a i).plan.input))
    {p : (i : ι) → Fin (n i+1) → Edge (G i) (C i) (N i) (B i)}
    (hp : PT R x (fun i => Solve.answer (a i).names.order (p i))) :
    PT R x (fun i => table (a i).edge (List.ofFn fun j => (p i j).1)) := by
  unfold Compile.Plan.input at h
  have g := h.left
  unfold Compile.Stage.input at g
  have data := g.localInput.left
  unfold Compile.Stage.entry at data
  have edge : PT _ _ (fun j => edgeName (a j.1).edge (a j.1).cs.data
      (Machine.record (fun i => (a i).names.order.data) j)) := data.left
  unfold edgeName at edge
  have names : PT R x (fun i => table (fun u => (a i).edge u.1) (a i).names.order.data) :=
    g.tabulate _ edge.left
  have hn : PT R x (fun i => ticks (n i+1)) := by
    apply (h.right.size.append (PT.const h.input (ticks 1))).eq
    intro i
    rw [ticks_append,Compile.Plan.rest_length]
  have result := Project.path_pt (ord := fun i => (a i).names.order) hp names hn
  exact result.eq (fun i => by simp only [table,List.map_ofFn,Function.comp_def])

end IntervalSums.Machine.Path.Counter
