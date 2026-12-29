/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineWordsSchedule
public import IntervalSums.MachinePack

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Decoding every counter word on four tapes

A candidate may run out of bits anywhere, even in a unary difference.
The decoder then supplies zeroes, exactly as in the total reader
'CutCode.unpack'. It emits the adjusted exponent of each row in unary
followed by its fixed-width little-endian symbol. The width stack stores
the accumulated exponent. No test of consistency is required.
-/
namespace IntervalSums.Machine.Words.Rows
open Fields hiding unpack
open SumProgram CutCode Schedule

def rowBits (w : Nat) (r : Row) := unary r.1 ++ word w r.2
def rankBits (w : Nat) (rs : List Row) := rs.flatMap (rowBits w)
def bits (w : Nat) (rs : List (List Row)) := rs.flatMap (rankBits w)

def padded : Nat → Tape → Tape
  | 0, _ => []
  | w+1, x => x.headD false :: padded w x.tail

@[simp] theorem padded_length (w : Nat) (x : Tape) : (padded w x).length = w := by
  induction w generalizing x with
  | zero => rfl
  | succ w ih => rw [padded, List.length_cons, ih]

theorem padded_value (w : Nat) (x : Tape) :
    value (padded w x) = value (x.take w) := by
  induction w generalizing x with
  | zero => rfl
  | succ w ih =>
    rw [padded,Binary.value_cons,ih]
    cases x with
    | nil => simp [Binary.value_nil]
    | cons b x => rw [List.take_succ_cons,Binary.value_cons]; rfl

theorem padded_eq (w : Nat) (x : Tape) :
    padded w x = word w (value (x.take w)) := by
  have hw := Binary.word_value (padded w x)
  rw [padded_length,padded_value] at hw
  exact hw.symm

theorem count_cons (x : Tape) : Machine.count (true :: x) = Machine.count x + 1 := by
  simp [Machine.count,List.idxOf_cons]

theorem rest_cons (x : Tape) : rest (true :: x) = rest x := by
  rw [rest,count_cons,List.drop_succ_cons]; rfl

theorem count_rest (x : Tape) : Machine.count x + (rest x).length ≤ x.length := by
  induction x with
  | nil => exact Nat.le_refl _
  | cons b x ih =>
    cases b
    · change 0 + x.length ≤ x.length+1; omega
    · rw [count_cons,rest_cons,List.length_cons]; omega

inductive Phase where
  | row | gap | exponent | recover | symbol | clear | rewind | done
  deriving DecidableEq, Repr

open Phase

def machine : Control Phase where
  enumerate _ := [row,gap,exponent,recover,symbol,clear,rewind,done]
  complete s := by cases s <;> decide
  instruction q h :=
    match q with
    | .row =>
      match h.dst with
      | some b => some (if b then .gap else .clear,⟨.stay,.stay,.stay,.pop⟩)
      | none => some (.rewind,⟨.stay,.stay,.stay,.stay⟩)
    | .gap =>
      match h.src with
      | some true => some (.gap,⟨.pop,.push true,.stay,.stay⟩)
      | some false => some (.exponent,⟨.stay,.stay,.stay,.stay⟩)
      | none => some (.exponent,⟨.push false,.stay,.stay,.stay⟩)
    | .exponent =>
      match h.width with
      | some _ => some (.exponent,⟨.push true,.pop,.push true,.stay⟩)
      | none => some (.recover,⟨.stay,.stay,.push false,.stay⟩)
    | .recover => h.src.map fun b => if b then (.recover,⟨.pop,.push true,.stay,.stay⟩)
        else (.symbol,⟨.pop,.stay,.stay,.stay⟩)
    | .symbol => h.dst.map fun b => if b then
          (.symbol,⟨.pop,.stay,.push (h.src.getD false),.pop⟩)
        else (.row,⟨.stay,.stay,.stay,.pop⟩)
    | .clear =>
      match h.width with
      | some _ => some (.clear,⟨.stay,.pop,.stay,.stay⟩)
      | none => some (.row,⟨.stay,.stay,.stay,.stay⟩)
    | .rewind =>
      match h.buf with
      | some b => some (.rewind,⟨.stay,.stay,.pop,.push b⟩)
      | none => some (.done,⟨.stay,.stay,.stay,.stay⟩)
    | .done => none

def program : Prog := ⟨Phase,machine,row⟩

theorem gap_run (x : Tape) (d : Nat) (b y : Tape) :
    machine.run (Machine.count x + 1) (.gap,⟨x,ticks d,b,y⟩) =
      some (.exponent,⟨false :: rest x,ticks (d+Machine.count x),b,y⟩) := by
  induction x generalizing d with
  | nil => rfl
  | cons v x ih =>
    cases v
    · rfl
    · rw [count_cons,rest_cons,show d+(Machine.count x+1)=d+1+Machine.count x by omega]
      have h := ih (d+1)
      rw [ticks_succ] at h
      exact h

theorem exponent_run (d : Nat) (x b y : Tape) :
    machine.run (d+1) (.exponent,⟨x,ticks d,b,y⟩) =
      some (.recover,⟨ticks d ++ x,[],false :: (ticks d ++ b),y⟩) := by
  induction d generalizing x b with
  | zero => rfl
  | succ d ih =>
    conv => lhs; rw [ticks_succ]
    rw [ticks_succ',List.append_assoc,List.append_assoc,List.singleton_append,List.singleton_append]
    exact ih (true :: x) (true :: b)

theorem recover_run (d : Nat) (x t b y : Tape) :
    machine.run (d+1) (.recover,⟨unary d ++ x,t,b,y⟩) =
      some (.symbol,⟨x,ticks d ++ t,b,y⟩) := by
  induction d generalizing t with
  | zero => rfl
  | succ d ih =>
    rw [unary_succ,List.cons_append,ticks_succ',List.append_assoc,List.singleton_append]
    exact ih (true :: t)


theorem symbol_run (w : Nat) (x t b y : Tape) :
    machine.run (w+1) (.symbol,⟨x,t,b,unary w ++ y⟩) =
      some (.row,⟨x.drop w,t,(padded w x).reverse ++ b,y⟩) := by
  induction w generalizing x b with
  | zero => rfl
  | succ w ih =>
    rw [unary_succ,List.cons_append,padded,List.reverse_cons,List.append_assoc,
      List.singleton_append]
    cases x with
    | nil =>
      have h := ih [] (false :: b)
      rw [List.drop_nil] at h ⊢
      exact h
    | cons a x => exact ih x (a :: b)

theorem clear_run (d : Nat) (x b y : Tape) :
    machine.run (d+1) (.clear,⟨x,ticks d,b,y⟩) =
      some (.row,⟨x,[],b,y⟩) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [ticks_succ]; exact ih

theorem rewind_run (b x y : Tape) :
    machine.run (b.length+1) (.rewind,⟨x,[],b,y⟩) =
      some (.done,streams x (b.reverse ++ y)) := by
  induction b generalizing y with
  | nil => rfl
  | cons a b ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (a :: y)

theorem unary_rev (d : Nat) (b : Tape) :
    (unary d).reverse ++ b = false :: (ticks d ++ b) := by
  rw [unary,List.reverse_append,List.reverse_replicate,List.append_assoc]; rfl

theorem unary_app (d : Nat) (x : Tape) :
    unary d ++ x = ticks d ++ false :: x := by
  rw [unary,List.append_assoc]; rfl

theorem one (w d : Nat) (x b y : Tape) :
    let a := d + Machine.count x
    let u := rest x
    machine.run (Machine.count x + 2*a + w + 5)
      (.row,⟨x,ticks d,b,true :: (unary w ++ y)⟩) =
      some (.row,⟨u.drop w,ticks a,(rowBits w (a,value (u.take w))).reverse ++ b,y⟩) := by
  let a := d + Machine.count x
  let u := rest x
  have g : machine.run 1 (.row,⟨x,ticks d,b,true :: (unary w ++ y)⟩) =
      some (.gap,⟨x,ticks d,b,unary w ++ y⟩) := rfl
  have e := exponent_run a (false :: u) b (unary w ++ y)
  have r := recover_run a u [] (false :: (ticks a ++ b)) (unary w ++ y)
  rw [unary_app,List.append_nil] at r
  have s := symbol_run w u (ticks a) (false :: (ticks a ++ b)) y
  rw [padded_eq] at s
  have h := machine.run_append (machine.run_append (machine.run_append
    (machine.run_append g (gap_run x d b _)) e) r) s
  rw [show 1+(Machine.count x+1)+(a+1)+(a+1)+(w+1)=Machine.count x+2*a+w+5 by omega] at h
  simp only [rowBits, List.reverse_append, List.append_assoc, unary_rev]
  exact h

theorem read_row_bounds (w d L : Nat) (x : Tape) (hx : d + x.length ≤ L) :
    let a := d + Machine.count x
    let u := rest x
    a + (u.drop w).length ≤ L ∧
    Machine.count x + 2*a + w + 5 ≤ 3*L+w+5 ∧
    (rowBits w (a,value (u.take w))).length ≤ L+1+w := by
  have := count_rest x
  simp only [rowBits,List.length_append,length_unary,length_word,List.length_drop]
  omega


def rankCost (w n L : Nat) := n*(3*L+w+5) + L + 2
def rankLength (w n L : Nat) := n*(L+1+w)

/-- The invariant charges a unary increase to input bits already read.
The run includes empty rows, incomplete symbols and a final rank reset. -/
theorem rank_run (w n d L : Nat) (x b y : Tape) (hx : d + x.length ≤ L) :
    let r := readRows w n d x
    let out := rankBits w r.1
    r.2.length ≤ L ∧ out.length ≤ rankLength w n L ∧
    ∃ k ≤ rankCost w n L, machine.run k (.row,⟨x,ticks d,b,rows w n ++ y⟩) =
      some (.row,⟨r.2,[],out.reverse ++ b,y⟩) := by
  induction n generalizing d x b with
  | zero =>
    refine ⟨Nat.le_trans (Nat.le_add_left _ _) hx,Nat.zero_le _,d+1+1,?_,?_⟩
    · rw [rankCost,Nat.zero_mul]; omega
    · exact clear_run d x b y
  | succ n ih =>
    let a := d + Machine.count x
    let u := rest x
    let hd := rowBits w (a,value (u.take w))
    obtain ⟨hr,ht,hl⟩ := read_row_bounds w d L x hx
    obtain ⟨hr',hl',k,hk,h⟩ := ih a (u.drop w) (hd.reverse ++ b) hr
    let st := Machine.count x + 2*a + w + 5
    simp only [readRows,rankBits,List.flatMap_cons,List.length_append, List.reverse_append,
      List.append_assoc, rows_succ, List.cons_append]
    refine ⟨hr',?_,st+k,?_,?_⟩
    · rw [rankLength,Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add hl' hl
    · unfold rankCost at hk ⊢
      rw [Nat.succ_mul]
      change st ≤ _ at ht
      omega
    · exact machine.run_append (one w d x b (rows w n ++ y)) h

theorem unpack_run (w n j L : Nat) (x b : Tape) (hx : x.length ≤ L) :
    let r := unpack w n j x
    let out := bits w r.1
    r.2.length ≤ L ∧ out.length ≤ j * rankLength w n L ∧
    ∃ k ≤ j * rankCost w n L, machine.run k (.row,⟨x,[],b,commands w n j⟩) =
      some (.row,⟨r.2,[],out.reverse ++ b,[]⟩) := by
  induction j generalizing x b with
  | zero => exact ⟨hx,Nat.zero_le _,0,Nat.zero_le _,rfl⟩
  | succ j ih =>
    let r := readRows w n 0 x
    obtain ⟨hr,hl,k,hk,h⟩ :=
      rank_run w n 0 L x b (commands w n j) (by rwa [Nat.zero_add])
    obtain ⟨hr',hl',m,hm,g⟩ := ih r.2 ((rankBits w r.1).reverse ++ b) hr
    simp only [unpack,bits,List.flatMap_cons,List.reverse_append,List.append_assoc,
      List.length_append,commands_succ]
    refine ⟨hr',?_,k+m,?_,machine.run_append h g⟩
    · rw [Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add hl' hl
    · rw [Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add hm hk


def time (w n j L : Nat) := j*rankCost w n L + 1 + (j*rankLength w n L + 1)

theorem run (w n j L : Nat) (x : Tape) (hx : x.length ≤ L) :
    let r := unpack w n j x
    Runs program (time w n j L) x (commands w n j) r.2 (bits w r.1) := by
  let r := unpack w n j x
  let out := bits w r.1
  obtain ⟨_,hl,k,hk,h⟩ := unpack_run w n j L x [] hx
  rw [List.append_nil] at h
  have a : machine.run 1 (.row,⟨r.2,[],out.reverse,[]⟩) =
      some (.rewind,⟨r.2,[],out.reverse,[]⟩) := rfl
  have g := rewind_run out.reverse r.2 []
  rw [List.length_reverse,List.reverse_reverse,List.append_nil] at g
  refine ⟨k+1+(out.length+1),?_,Phase.done,machine.run_append (machine.run_append h a) g,rfl⟩
  exact Nat.add_le_add (Nat.add_le_add_right hk _) (Nat.add_le_add_right hl _)

end IntervalSums.Machine.Words.Rows

namespace IntervalSums.Machine.Words.Decode
open Fields hiding unpack
open Multitape SumProgram CutCode

def program := SumProgram.seq Schedule.program Rows.program

def stackTime (w n j L : Nat) := Schedule.cost w n j + 1 + Rows.time w n j L

theorem run (w n j L : Nat) (x : Tape) (hx : x.length ≤ L) :
    let r := unpack w n j x
    Runs program (stackTime w n j L) (Schedule.input w n j x) [] r.2 (Rows.bits w r.1) :=
  (Schedule.run w n j x).seq (Rows.run w n j L x hx)

def tm := compile program.machine

/-- All input parameters start on a single tape. The residual bits
on the first tape are exactly those returned by the Lean reader. -/
theorem tapes (w n j : Nat) (x : Tape) :
    let r := unpack w n j x
    let start := setup (program.start, streams (Schedule.input w n j x) [])
    ∃ k ≤ 2*stackTime w n j x.length, ∃ s,
      tm.Halts k start (setup (s,streams r.2 (Rows.bits w r.1))) ∧
      ∀ i ≤ k, ∀ z, tm.run i start = some z →
        space z.2 ≤ w+n+j+x.length+7+4*i := by
  obtain ⟨k,hk,s,h⟩ := (run w n j x.length x (Nat.le_refl _)).tapes
  refine ⟨k,hk,s,h,?_⟩
  intro i _ z hz
  have e := tm.run_space hz
  simp only [setup, streams, space, layout, span_strip, Schedule.input, List.length_append,
    length_unary,List.length_nil] at e
  unfold space
  omega

end IntervalSums.Machine.Words.Decode
