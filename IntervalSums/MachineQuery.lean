/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLookup
public import IntervalSums.MachineTapes

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A single input tape for a matrix query

Read two unary indices, invoke the matrix scan and clear its unread suffix.
The indices and matrix start together on one tape. After the run only the
output tape is nonblank. The cost includes all rearrangement and cleanup.
-/
namespace IntervalSums.Machine.Query
open Fields Multitape

inductive State where
  | index (more : Bool)
  | restore
  | fetch (q : Lookup.State)
  | drain
  deriving DecidableEq, Repr

open State

def machine : Control State where
  enumerate _ := [index true, index false, restore, drain] ++ Lookup.machine.states.map fetch
  complete q := by
    cases q with
    | fetch s => exact List.mem_append_right _ (List.mem_map.mpr ⟨s, Lookup.machine.complete s, rfl⟩)
    | index b => cases b <;> decide
    | _ => decide
  instruction q h :=
    match q with
    | .index m => h.src.map fun b =>
        (if b then .index m else if m then .index false else .restore,
          ⟨.pop,.stay,.push b,.stay⟩)
    | .restore =>
        match h.buf with
        | some b => some (.restore, ⟨.stay,.stay,.pop,.push b⟩)
        | none => some (.fetch .outer, ⟨.stay,.stay,.stay,.stay⟩)
    | .fetch s =>
        match Lookup.machine.instruction s h with
        | some (s', ops) => some (.fetch s', ops)
        | none => if s = .sub .fetch .done then some (.drain, ⟨.stay,.stay,.stay,.stay⟩) else none
    | .drain => h.src.map fun _ => (.drain, ⟨.pop,.stay,.stay,.stay⟩)

def input (i j : Nat) (m : Tape) := unary i ++ (unary j ++ m)
def initial (x : Tape) : Config State := (index true, ⟨x,[],[],[]⟩)
def final (y : Tape) : Config State := (drain, ⟨[],[],[],y⟩)
def lift (x : Config Lookup.State) : Config State := (fetch x.1, x.2)
def tm := compile machine

theorem index_run (m : Bool) (n : Nat) (xs acc : Tape) :
    machine.run (n+1) (index m, ⟨unary n ++ xs,[],acc,[]⟩) =
      some (if m then index false else restore, ⟨xs,[],(unary n).reverse ++ acc,[]⟩) := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih =>
    rw [Lookup.unary_succ, List.cons_append, List.reverse_cons, List.append_assoc,
      List.singleton_append]
    exact ih (true :: acc)

theorem restore_run (xs acc y : Tape) :
    machine.run (acc.length+1) (restore, ⟨xs,[],acc,y⟩) =
      some (lift (Lookup.clean .outer xs (acc.reverse ++ y))) := by
  induction acc generalizing y with
  | nil => rfl
  | cons b acc ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih (b :: y)

theorem init_run (i j : Nat) (m : Tape) :
    machine.run (2*(i+j+2)+1) (initial (input i j m)) =
      some (lift (Lookup.clean .outer m (unary i ++ unary j))) := by
  have a := index_run true i (unary j ++ m) []
  rw [List.append_nil] at a
  have ab := machine.run_append a (index_run false j m (unary i).reverse)
  have abc := machine.run_append ab (restore_run m _ [])
  rw [List.length_append, List.length_reverse, List.length_reverse, length_unary,
    length_unary, List.reverse_append, List.reverse_reverse, List.reverse_reverse, List.append_nil] at abc
  rw [show 2*(i+j+2)+1 = i+1+(j+1)+(j+1+(i+1)+1) by omega]
  exact abc

theorem sub_run {t : Nat} {x y : Config Lookup.State}
    (h : Lookup.machine.run t x = some y) :
    machine.run t (lift x) = some (lift y) := by
  induction t generalizing x with
  | zero =>
    have e : x = y := Option.some.inj h
    rw [e]; rfl
  | succ t ih =>
    rw [Control.run] at h ⊢
    obtain ⟨x',e,hx⟩ := Option.bind_eq_some_iff.mp h
    have e' : machine.step (lift x) = some (lift x') := by
      rw [Control.step] at e
      cases hi : Lookup.machine.instruction x.1 (heads x.2) with
      | none => rw [hi] at e; contradiction
      | some qr =>
        obtain ⟨q,ops⟩ := qr
        rw [hi, Option.map_some, Option.some.injEq] at e
        subst x'
        change Option.map (fun i : State × Four Op => (i.1, applyOps i.2 x.2))
          (match Lookup.machine.instruction x.1 (heads x.2) with
          | some (q', ops') => some (fetch q', ops')
          | none => if x.1 = .sub .fetch .done then some (drain, ⟨.stay,.stay,.stay,.stay⟩)
              else none) = _
        rw [hi]
        rfl
    rw [e', Option.bind_some]
    exact ih hx

theorem drain_run (xs y : Tape) :
    machine.run xs.length (drain, ⟨xs,[],[],y⟩) = some (final y) := by
  induction xs with
  | nil => rfl
  | cons b xs ih => exact ih

theorem run {i j t : Nat} {m tail y : Tape} (ht : t ≤ 6*m.length) (hl : tail.length ≤ m.length)
    (h : Lookup.machine.Halts t (Lookup.clean .outer m (unary i ++ unary j))
      (Lookup.clean (.sub .fetch .done) tail y)) :
    ∃ n ≤ 7 * (input i j m).length, machine.Halts n (initial (input i j m)) (final y) := by
  have a := machine.run_append (init_run i j m) (sub_run h.1)
  have b : machine.run (tail.length + 1) (lift (Lookup.clean (.sub .fetch .done) tail y)) =
      some (final y) := drain_run tail y
  refine ⟨_, ?_, machine.run_append a b, rfl⟩
  simp only [input, List.length_append, length_unary]
  omega

/-- The input starts on the first tape, the answer ends on the fourth,
and all other tapes are blank at both endpoints. Count the represented
cells on all four tapes at every intermediate computation step. -/
def Computes (x y : Tape) : Prop :=
  ∃ n ≤ 14 * x.length,
    tm.Halts n (setup (initial x)) (setup (final y)) ∧
    ∀ k ≤ n, ∀ z, tm.run k (setup (initial x)) = some z →
      space z.2 ≤ 57 * x.length + 4

theorem computes {i j t : Nat} {m tail y : Tape} (ht : t ≤ 6*m.length) (hl : tail.length ≤ m.length)
    (h : Lookup.machine.Halts t (Lookup.clean .outer m (unary i ++ unary j))
      (Lookup.clean (.sub .fetch .done) tail y)) : Computes (input i j m) y := by
  obtain ⟨n, hn, e⟩ := run ht hl h
  refine ⟨2*n, by omega, simulate machine e, ?_⟩
  intro k hk z hz
  have bound := tm.run_space hz
  simp only [initial, setup, space, layout, span_strip, List.length_nil] at bound
  unfold space
  omega

end IntervalSums.Machine.Query
