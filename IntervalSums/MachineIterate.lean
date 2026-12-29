/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLoad
public import IntervalSums.MachineKeep

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Iterating a fixed program with a command prefix

The input contains the initial table followed by one marked copy of the
commands for each round. The loader separates these two streams. In each
round the controller transfers one command block onto the front of the
current table, invokes the program with the rest of the schedule protected,
and repeats until the schedule is empty. The same finite control works
for all command lengths, table lengths and numbers of rounds.
-/
namespace IntervalSums.Machine.Iterate
open Fields Multitape SumProgram

def schedule : Nat → Tape → Tape
  | 0, _ => []
  | n+1, c => Frame.encode c.reverse (schedule n c)

def input (c : Tape) (n : Nat) (x : Tape) := Load.input x (schedule n c)

@[simp] theorem length_schedule (n : Nat) (c : Tape) :
    (schedule n c).length = n * (2*c.length+1) := by
  induction n with
  | zero => rw [Nat.zero_mul]; rfl
  | succ n ih =>
    rw [schedule, Frame.length_encode, List.length_reverse, ih, Nat.succ_mul n, Nat.add_comm]

@[simp] theorem length_input (c : Tape) (n : Nat) (x : Tape) :
    (input c n x).length = 2*x.length + 1 + n*(2*c.length+1) := by
  rw [input,Load.length_input,length_schedule]

inductive State (Q : Type) where
  | start | bit
  | call (q : Q)
  deriving DecidableEq, Repr

open State
variable (p : Prog)

/-- Here p is already able to run above a saved destination suffix. -/
def machine : Control (State p.State) where
  enumerate _ := [start, bit] ++ p.machine.states.map call
  complete v := by
    cases v with
    | call q => exact List.mem_append_right _ (List.mem_map_of_mem (p.machine.complete q))
    | _ => apply List.mem_append_left; simp
  instruction s h :=
    match s with
    | .start => h.dst.map fun b => (if b then bit else call p.start,⟨.stay,.stay,.stay,.pop⟩)
    | .bit => h.dst.map fun b => (start,⟨.push b,.stay,.stay,.pop⟩)
    | .call q =>
      match p.machine.instruction q h with
      | some (q',a) => some (call q',a)
      | none => some (start,Arithmetic.idle)

def loop : Prog := ⟨State p.State,machine p,start⟩

def clean {Q : Type} (q : State Q) (x y : Tape) := (q,streams x y)

theorem prepend (bs xs ys : Tape) :
    (machine p).run (2*bs.length+1) (clean start xs (Frame.encode bs ys)) =
      some (clean (call p.start) (bs.reverse ++ xs) ys) := by
  induction bs generalizing xs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.mul_succ]
    exact ih (b :: xs)

theorem block (c : Tape) (m : Nat) (xs : Tape) :
    (machine p).run (2*c.length+1) (clean start xs (schedule (m+1) c)) =
      some (clean (call p.start) (c ++ xs) (schedule m c)) := by
  have h := prepend p c.reverse xs (schedule m c)
  rw [List.length_reverse,List.reverse_reverse] at h
  exact h

theorem invoke {t : Nat} {x y u v : Tape} (h : Runs p t x y u v) :
    ∃ k ≤ t+1, (machine p).run k (clean (call p.start) x y) = some (clean start u v) := by
  obtain ⟨n,hn,q,h,hs⟩ := h
  have hi := p.machine.lift_run (machine p) call (by
    intro a b c d he
    change (match p.machine.instruction a b with
      | some (c',d') => some (call c',d')
      | none => some (start,Arithmetic.idle)) = _
    rw [he]) h
  have he : (machine p).run 1 (clean (call q) u v) = some (clean start u v) := by
    rw [Control.step,Option.map_eq_none_iff] at hs
    change p.machine.instruction q (heads (streams u v)) = none at hs
    change ((match p.machine.instruction q (heads (streams u v)) with
      | some (c,d) => some (call c,d)
      | none => some (start,Arithmetic.idle)).map
      (fun i : State p.State × Four Op => (i.1,applyOps i.2 (streams u v)))).bind
      ((machine p).run 0) = _
    rw [hs]
    rfl
  exact ⟨n+1,by omega,(machine p).run_append hi he⟩

/-- Each command block requires two transitions per bit and one for the end
marker. One more returns control after the subroutine halts. -/
theorem loop_run (x : Nat → Tape) (c : Tape) {n u : Nat}
    (h : ∀ i < n, ∀ zs, Runs p u (c ++ x i) zs (x (i+1)) zs) :
    Runs (loop p) (n*(2*c.length+u+2)) (x 0) (schedule n c) (x n) [] := by
  have follow (m i : Nat) (hi : i+m = n) :
      ∃ k ≤ m*(2*c.length+u+2), (machine p).run k
        (clean start (x i) (schedule m c)) = some (clean start (x n) []) := by
    induction m generalizing i with
    | zero =>
      rw [Nat.add_zero] at hi
      subst i
      exact ⟨0,Nat.zero_le _,rfl⟩
    | succ m ih =>
      have hb := block p c m (x i)
      obtain ⟨k,hk,hc⟩ := invoke p (h i (by omega) (schedule m c))
      obtain ⟨j,hj,he⟩ := ih (i+1) (by omega)
      rw [Nat.succ_mul]
      exact ⟨_,by omega,(machine p).run_append ((machine p).run_append hb hc) he⟩
  obtain ⟨k,hk,he⟩ := follow n 0 (Nat.zero_add _)
  exact ⟨k,hk,start,he,rfl⟩

def program := SumProgram.seq Load.program (loop (Keep.program p))

/-- Stack transitions for n rounds, with per-round allowance t,
table length bound l and command length k. -/
def cost (n t l k : Nat) := 4*l + 3 + n*(4*t + 6*l + 9*k + 10)

theorem cost_mono {n n' t t' l l' k k' : Nat}
    (hn : n ≤ n') (ht : t ≤ t') (hl : l ≤ l') (hk : k ≤ k') :
    cost n t l k ≤ cost n' t' l' k' := by
  apply Nat.add_le_add (by omega)
  exact Nat.mul_le_mul hn (by omega)

theorem cost_eq (n t l k : Nat) :
    cost n t l k = 2*(2*l+1+n*(2*k+1)) + 1 +
      n*(2*k + Keep.cost t (k+l) l + 2) := by
  rw [cost,Nat.mul_add 2 (2*l+1),Nat.mul_left_comm 2 n]
  have e : 4*t + 6*l + 9*k + 10 = 2*(2*k+1) + (2*k + Keep.cost t (k+l) l + 2) := by
    unfold Keep.cost
    omega
  rw [e,Nat.mul_add n]
  omega

variable (x : Nat → Tape) (c : Tape) {n t l : Nat}

/-- The same program handles an arbitrary number of rounds, including
zero. Each call consumes the prefix and current table and leaves only
the next table. Both scratch tapes and the schedule are blank at the end. -/
theorem run (h : ∀ i < n, Runs p t (c ++ x i) [] (x (i+1)) [])
    (hx : ∀ i ≤ n, (x i).length ≤ l) :
    Runs (program p) (cost n t l c.length) (input c n (x 0)) [] (x n) [] := by
  have hp (i : Nat) (hi : i < n) (zs : Tape) :
      Runs (Keep.program p) (Keep.cost t (c.length+l) l) (c ++ x i) zs (x (i+1)) zs := by
    have hu := Keep.run (h i hi) zs
    apply hu.mono
    apply Keep.cost_mono (Nat.le_refl _) _ (hx (i+1) hi)
    rw [List.length_append]
    exact Nat.add_le_add_left (hx i (Nat.le_of_lt hi)) _
  have ha := Load.run (x 0) (schedule n c)
  have hb := loop_run (Keep.program p) x c hp
  apply (ha.seq hb).mono
  rw [cost_eq,Load.length_input,length_schedule]
  have := hx 0 (Nat.zero_le _)
  omega

theorem tapes (h : ∀ i < n, Runs p t (c ++ x i) [] (x (i+1)) [])
    (hx : ∀ i ≤ n, (x i).length ≤ l) :
    let tm := compile (program p).machine
    let src := setup ((program p).start, streams (input c n (x 0)) [])
    ∃ k ≤ 2*cost n t l c.length, ∃ q, tm.Halts k src (setup (q,streams (x n) [])) ∧
      ∀ j ≤ k, ∀ z, tm.run j src = some z →
        space z.2 ≤ (input c n (x 0)).length + 8*cost n t l c.length + 4 := by
  intro tm src
  obtain ⟨k,hk,q,he⟩ := (run p x c h hx).tapes
  refine ⟨k,hk,q,he,?_⟩
  intro j hj z hz
  have hs := tm.run_space hz
  simp only [src,streams,setup,space,layout,span_strip,List.length_nil] at hs
  unfold space
  omega

end IntervalSums.Machine.Iterate
