/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachinePathStep
public import IntervalSums.MachineAssemble

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Maximizing over the outgoing arcs of each vertex

A one introduces a candidate, a zero closes a row. A row may be
empty. Each iteration keeps one pair of fields. Between rows both
scratch tapes are empty. The next table stays in reverse bit order
until its final pass.
-/
namespace IntervalSums.Machine.Path
open SumProgram
local infixl:60 " ⋄ " => SumProgram.seq

namespace More
open Fields

inductive State (α : Type) where
  | start | call (q : α) | done

open State
variable (p : Prog)

def machine : Control (State p.State) where
  enumerate _ := [start,done] ++ p.machine.states.map call
  complete v := by
    cases v with
    | call q => exact List.mem_append_right _ (List.mem_map_of_mem (p.machine.complete q))
    | _ => apply List.mem_append_left; simp
  instruction q h :=
    match q with
    | .start => h.src.map fun b => (if b then call p.start else done,⟨.pop,.stay,.stay,.stay⟩)
    | .call s =>
      match p.machine.instruction s h with
      | some (s',a) => some (call s',a)
      | none => some (start,Arithmetic.idle)
    | .done => none

def program : Prog := ⟨_,machine p,start⟩

theorem invoke {t : Nat} {x y u v : Tape} (h : Runs p t x y u v) :
    ∃ k ≤ t+2, (machine p).run k (start,streams (true :: x) y) = some (start,streams u v) := by
  obtain ⟨n,hn,q,h,hs⟩ := h
  have hi := p.machine.lift_run (machine p) call (by
    intro a b c d he
    change (match p.machine.instruction a b with
      | some (c',d') => some (call c',d')
      | none => some (start,Arithmetic.idle)) = _
    rw [he]) h
  have he : (machine p).run 1 (call q,streams u v) = some (start,streams u v) := by
    rw [Control.step,Option.map_eq_none_iff] at hs
    change p.machine.instruction q (heads (streams u v)) = none at hs
    change ((match p.machine.instruction q (heads (streams u v)) with
      | some (c,d) => some (call c,d)
      | none => some (start,Arithmetic.idle)).map
      (fun i : State p.State × Four Op => (i.1,applyOps i.2 (streams u v)))).bind
      ((machine p).run 0) = _
    rw [hs]
    rfl
  have g := (machine p).run_append hi he
  exact ⟨n+2,by omega,g⟩

theorem stop (x y : Tape) : Runs (program p) 1 (false :: x) y x y :=
  ⟨1,by omega,done,rfl,rfl⟩

theorem cons {t m : Nat} {x y u v w z : Tape} (h : Runs p t x y u v)
    (g : Runs (program p) m u v w z) :
    Runs (program p) (t+2+m) (true :: x) y w z := by
  obtain ⟨i,hi,e⟩ := invoke p h
  obtain ⟨j,hj,q,hg,hs⟩ := g
  exact ⟨_,Nat.add_le_add hi hj,q,(machine p).run_append e hg,hs⟩

end More

def row : List Term → Tape → Tape
  | [],xs => false :: xs
  | t::ts,xs => true :: fields t (row ts xs)

def body (ts : List Term) := row ts []
def input (ts : List Term) := record none ++ body ts
def best (ts : List Term) := ts.foldl step none

def Ready (s : Nat) (ts : List Term) : Prop :=
  ∀ t ∈ ts, t.FitsIn s ∧ Fits s t.result

theorem row_append (ts : List Term) (xs : Tape) : body ts ++ xs = row ts xs := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    unfold body at *
    simp only [row,fields,payload,List.cons_append,List.append_assoc,ih]

theorem step_fits {s : Nat} {a : Cell} {t : Term} (ha : Fits s a) (ht : Fits s t.result) :
    Fits s (step a t) := by
  unfold step keep
  split
  · exact ha
  · split <;> assumption

theorem fold_fits {s : Nat} {ts : List Term} {a : Cell} (ha : Fits s a) (ht : Ready s ts) :
    Fits s (ts.foldl step a) := by
  induction ts generalizing a with
  | nil => exact ha
  | cons t ts ih =>
    exact ih (step_fits ha (ht _ List.mem_cons_self).2) (fun u hu => ht u (List.mem_cons_of_mem _ hu))

theorem none_fits {s : Nat} (h : 7 ≤ s) : Fits s none := ⟨h,h⟩

theorem row_run {s : Nat} (a : Cell) (ts : List Term) (xs ys : Tape)
    (ha : Fits s a) (ht : Ready s ts) :
    Runs (More.program update) (ts.length * (stepTime s + 2) + 1)
      (row ts xs) (memory a ys) xs (memory (ts.foldl step a) ys) := by
  induction ts generalizing a with
  | nil => exact (More.stop _ _ _).mono (by simp)
  | cons t ts ih =>
    have hu := update_run t a (row ts xs) ys ha (ht _ List.mem_cons_self).1
    have hv := ih (step a t) (step_fits ha (ht _ List.mem_cons_self).2)
      (fun u hu => ht u (List.mem_cons_of_mem _ hu))
    exact (More.cons update hu hv).mono (by rw [List.length_cons,Nat.succ_mul];omega)

def start := Canonical.copy ⋄ Canonical.copy
def write := rev Canonical.copy ⋄ rev Canonical.copy ⋄ Batch.Reverse.program ⋄ Batch.Reverse.program
def one := start ⋄ More.program update ⋄ write

theorem start_run (xs ys : Tape) :
    Runs start 35 (record none ++ xs) ys xs (memory none ys) := by
  rw [record,List.append_assoc]
  exact (Canonical.copy_run (key none) _ ys).seq (Canonical.copy_run (score none) xs _)

theorem write_run {s : Nat} (a : Cell) (xs ys : Tape) (ha : Fits s a) :
    Runs write (6*s+13) xs (memory a ys) xs ((record a).reverse ++ ys) := by
  let v := ratField (score a) ++ xs
  have hu := (Canonical.copy_run (score a) (ratField (key a) ++ ys) xs).rev.seq
    (Canonical.copy_run (key a) ys v).rev
  have hv := hu.seq (Batch.Reverse.run (key a) v ys)
  rw [record,List.reverse_append,List.append_assoc]
  apply (hv.seq (Batch.Reverse.run (score a) xs _)).mono
  obtain ⟨_,_⟩ := ha
  omega

def oneTime (s k : Nat) := k * (stepTime s+2) + 6*s + 51

theorem one_run {s k : Nat} (ts : List Term) (xs ys : Tape)
    (hs : 7 ≤ s) (ht : Ready s ts) (hk : ts.length ≤ k) :
    Runs one (oneTime s k) (input ts ++ xs) ys xs ((record (best ts)).reverse ++ ys) := by
  rw [input,List.append_assoc,row_append]
  have h := (start_run (row ts xs) ys).seq (row_run none ts xs ys (none_fits hs) ht)
  apply (h.seq (write_run _ _ _ (fold_fits (none_fits hs) ht))).mono
  have := Nat.mul_le_mul_right (stepTime s+2) hk
  unfold oneTime
  omega

def entries (xs : List Cell) := xs.flatMap record
def program := Batch.Loop.program one ⋄ Assemble.finish

theorem batch_run {s k : Nat} (ts : List (List Term)) (ys : Tape) (hs : 7 ≤ s)
    (ht : ∀ t ∈ ts, Ready s t ∧ t.length ≤ k) :
    Runs (Batch.Loop.program one) (ts.length * (oneTime s k+2))
      (ts.flatMap input) ys [] ((entries (ts.map best)).reverse ++ ys) := by
  induction ts generalizing ys with
  | nil => exact ⟨0,Nat.zero_le _,none,rfl,rfl⟩
  | cons t ts ih =>
    have hu := one_run t (ts.flatMap input) ys hs (ht _ List.mem_cons_self).1
      (ht _ List.mem_cons_self).2
    have hh : 0 < (input t ++ ts.flatMap input).length := by
      rw [input,List.length_append,List.length_append,show (record none).length = 14 from rfl]
      omega
    obtain ⟨i,hi,e⟩ := Batch.Loop.invoke one hh hu
    obtain ⟨j,hj,q,hg,hhalt⟩ := ih ((record (best t)).reverse ++ ys)
      (fun u hu => ht u (List.mem_cons_of_mem _ hu))
    rw [List.flatMap_cons, List.map_cons,entries,List.flatMap_cons,List.reverse_append,
      List.append_assoc,List.length_cons,Nat.succ_mul]
    exact ⟨_,by omega,q,(Batch.Loop.machine one).run_append e hg,hhalt⟩

theorem length_entries {s : Nat} (xs : List Cell) (h : ∀ a ∈ xs, Fits s a) :
    (entries xs).length ≤ xs.length * (2*s) := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨_,_⟩ := h _ List.mem_cons_self
    specialize ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    rw [show entries (x::xs) = record x ++ entries xs from List.flatMap_cons,
      List.length_append,record,List.length_append,List.length_cons,Nat.succ_mul]
    omega

def stackTime (s k m : Nat) := m * (oneTime s k+2) + 1 + m*(2*s)

theorem run {s k m : Nat} (ts : List (List Term)) (hs : 7 ≤ s) (hm : ts.length ≤ m)
    (ht : ∀ t ∈ ts, Ready s t ∧ t.length ≤ k) :
    Runs program (stackTime s k m) (ts.flatMap input) [] (entries (ts.map best)) [] := by
  have hb := batch_run ts [] hs ht
  rw [List.append_nil] at hb
  apply (hb.seq (Assemble.finish_run _)).mono
  have he := length_entries (s := s) (ts.map best) (by
    intro a ha
    obtain ⟨t,tmem,rfl⟩ := List.mem_map.mp ha
    exact fold_fits (none_fits hs) (ht _ tmem).1)
  rw [List.length_map] at he
  have := Nat.mul_le_mul_right (oneTime s k+2) hm
  have := Nat.mul_le_mul_right (2*s) hm
  unfold stackTime
  omega

end IntervalSums.Machine.Path
