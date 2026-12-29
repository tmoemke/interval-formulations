/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSumProgram
public import IntervalSums.MachineFrame

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Applying a program with a saved destination

A program transforming one tape into another may expect a blank destination.
Frame its active stacks above the saved destination and run the compiled
control. The input and result are ordinary bit streams, so both framing
and removal of the frame are included in the running time. No transition
depends on the length or contents of the saved destination.
-/
namespace IntervalSums.Machine.Keep
open Fields SumProgram

inductive State (Q : Type) where
  | collect
  | pack
  | mark
  | call (q : Frame.State Q)
  | unpack
  | get
  | restore
  deriving DecidableEq, Repr

open State
variable (p : Prog)

def machine : Control (State p.State) where
  enumerate _ := [collect, pack, mark, unpack, get, restore] ++
    (Frame.machine p.machine).states.map call
  complete v := by
    cases v with
    | call q =>
      exact List.mem_append_right _
        (List.mem_map_of_mem ((Frame.machine p.machine).complete q))
    | _ => apply List.mem_append_left; simp
  instruction q h :=
    match q with
    | .collect =>
      match h.src with
      | some b => some (collect, ⟨.pop,.stay,.push b,.stay⟩)
      | none => some (pack, ⟨.push false,.push false,.stay,.push false⟩)
    | .pack =>
      match h.buf with
      | some b => some (mark, ⟨.push b,.stay,.pop,.stay⟩)
      | none => some (call (.start p.start), ⟨.stay,.stay,.push false,.stay⟩)
    | .mark => some (pack, ⟨.push true,.stay,.stay,.stay⟩)
    | .call s =>
      match (Frame.machine p.machine).instruction s h with
      | some (t,ops) => some (call t,ops)
      | none => some (unpack, ⟨.stay,.pop,.pop,.pop⟩)
    | .unpack => h.src.map fun b => (if b then get else restore, ⟨.pop,.stay,.stay,.stay⟩)
    | .get => h.src.map fun b => (unpack, ⟨.pop,.stay,.push b,.stay⟩)
    | .restore => h.buf.map fun b => (restore, ⟨.push b,.stay,.pop,.stay⟩)

def program : Prog := ⟨State p.State, machine p, collect⟩

theorem collect_run (x acc zs : Tape) :
    (machine p).run (x.length+1) (collect, ⟨x,[],acc,zs⟩) =
      some (pack, ⟨[false],[false],x.reverse ++ acc,false :: zs⟩) := by
  induction x generalizing acc with
  | nil => rfl
  | cons b x ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih (b :: acc)

theorem pack_run (bits acc zs : Tape) :
    (machine p).run (2*bits.length+1)
      (pack, ⟨Frame.encode acc [],[false],bits,false :: zs⟩) =
      some (call (.start p.start),
        Frame.framed (streams (bits.reverse ++ acc) []) (streams [] zs)) := by
  induction bits generalizing acc with
  | nil => rfl
  | cons b bits ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      show 2*(bits.length+1)+1 = 2*bits.length+1+1+1 by omega]
    exact ih (b :: acc)

theorem prepare (x zs : Tape) :
    (machine p).run (3*x.length+2) (collect, streams x zs) =
      some (call (.start p.start), Frame.framed (streams x []) (streams [] zs)) := by
  have ha := collect_run p x [] zs
  have hb := pack_run p x.reverse [] zs
  rw [List.append_nil] at ha
  rw [List.length_reverse, List.reverse_reverse, List.append_nil] at hb
  rw [show 3*x.length+2 = x.length+1+(2*x.length+1) by omega]
  exact (machine p).run_append ha hb

theorem unpack_run (bits acc zs : Tape) :
    (machine p).run (2*bits.length+1) (unpack, ⟨Frame.encode bits [],[],acc,zs⟩) =
      some (restore, ⟨[],[],bits.reverse ++ acc,zs⟩) := by
  induction bits generalizing acc with
  | nil => rfl
  | cons b bits ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      show 2*(bits.length+1)+1 = 2*bits.length+1+1+1 by omega]
    exact ih (b :: acc)

theorem restore_run (buf acc zs : Tape) :
    (machine p).run buf.length (restore, ⟨acc,[],buf,zs⟩) =
      some (restore, streams (buf.reverse ++ acc) zs) := by
  induction buf generalizing acc with
  | nil => rfl
  | cons b buf ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih (b :: acc)

theorem finish (q : p.State) (y zs : Tape) :
    (machine p).run (3*y.length+2)
      (call (.stop q), Frame.framed (streams y []) (streams [] zs)) =
      some (restore, streams y zs) := by
  have ha := unpack_run p y [] zs
  have hb := restore_run p y.reverse [] zs
  rw [List.append_nil] at ha
  rw [List.length_reverse, List.reverse_reverse, List.append_nil] at hb
  rw [show 3*y.length+2 = 2*y.length+1+y.length+1 by omega]
  have h := (machine p).run_append ha hb
  exact h

theorem invoke {x y : Tape} {q : p.State} {k : Nat}
    (h : p.machine.Halts k (p.start, streams x []) (q, streams y [])) (zs : Tape) :
    (machine p).run (4*k+2)
      (call (.start p.start), Frame.framed (streams x []) (streams [] zs)) =
      some (call (.stop q), Frame.framed (streams y []) (streams [] zs)) := by
  have hf := Frame.simulate _ h (streams [] zs)
  refine Control.lift_run (Frame.machine p.machine) (machine p) call ?_ hf.1
  intro s h s' ops e
  change (match (Frame.machine p.machine).instruction s h with
    | some (t,a) => some (call t,a)
    | none => some (unpack, ⟨.stay,.pop,.pop,.pop⟩)) = _
  rw [e]

def cost (n a b : Nat) := 4*n + 3*(a+b) + 6

theorem cost_mono {n n' a a' b b' : Nat} (hn : n ≤ n') (ha : a ≤ a') (hb : b ≤ b') :
    cost n a b ≤ cost n' a' b' := by
  unfold cost
  omega

/-- The wrapper has exactly this overhead for any terminating run. -/
theorem exact_steps {x y : Tape} {q : p.State} {n : Nat}
    (h : p.machine.Halts n (p.start, streams x []) (q, streams y [])) (zs : Tape) :
    (machine p).Halts (cost n x.length y.length)
      (collect, streams x zs) (restore, streams y zs) := by
  have hu := (machine p).run_append (prepare p x zs) (invoke p h zs)
  rw [show cost n x.length y.length =
      (3*x.length+2)+(4*n+2)+(3*y.length+2) by unfold cost; omega]
  exact ⟨(machine p).run_append hu (finish p q y zs), rfl⟩

theorem run {p : Prog} {x y : Tape} {n : Nat}
    (h : Runs p n x [] y []) (zs : Tape) :
    Runs (program p) (cost n x.length y.length) x zs y zs := by
  obtain ⟨k,hk,q,hp⟩ := h
  exact ⟨_, cost_mono hk (Nat.le_refl _) (Nat.le_refl _), restore, exact_steps p hp zs⟩

end IntervalSums.Machine.Keep
