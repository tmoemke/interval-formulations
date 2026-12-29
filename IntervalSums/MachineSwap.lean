/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineApply

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Exchanging adjacent fields

While the first field is held in reverse on the buffer, the second is
held in reverse above a marker on the destination. Returning them in the
same order exchanges their positions on the source. Reversing the roles
of source and destination also works for an arbitrary stack program.
-/
namespace IntervalSums.Machine
open Fields

def exchange {α : Type} (x : Four α) : Four α := ⟨x.dst,x.width,x.buf,x.src⟩

def flipped {Q : Type} (p : Control Q) : Control Q where
  enumerate _ := p.states
  complete := p.complete
  instruction q h := (p.instruction q (exchange h)).map fun a => (a.1,exchange a.2)

theorem flip_run {Q : Type} (p : Control Q) {n : Nat} {q v : Q} {x y : Four Tape}
    (h : p.run n (q,x) = some (v,y)) :
    (flipped p).run n (q,exchange x) = some (v,exchange y) := by
  induction n generalizing q x with
  | zero =>
    rw [Control.run, Option.some.injEq, Prod.mk.injEq] at h
    rw [h.1,h.2]
    rfl
  | succ n ih =>
    rw [Control.run] at h ⊢
    obtain ⟨⟨q',z⟩,e,hx⟩ := Option.bind_eq_some_iff.mp h
    change Option.map (fun i : Q × Four Op => (i.1,applyOps i.2 x)) (p.instruction q (heads x)) =
      some (q',z) at e
    obtain ⟨⟨u,a⟩,ea,he⟩ := Option.map_eq_some_iff.mp e
    change (u,applyOps a x) = (q',z) at he
    rw [Prod.mk.injEq] at he
    rw [← he.1,← he.2] at hx
    have e' : (flipped p).step (q,exchange x) = some (u,exchange (applyOps a x)) := by
      change Option.map (fun i : Q × Four Op => (i.1,applyOps i.2 (exchange x)))
        ((p.instruction q (heads x)).map fun i => (i.1,exchange i.2)) = _
      rw [ea]
      rfl
    rw [e',Option.bind_some]
    exact ih hx

namespace Swap
inductive State where
  | headA | bodyA | headB | bodyB | mark (more : Bool)
  | restoreA | restoreB | bit | done
  deriving DecidableEq, Repr

open State

def machine : Control State where
  enumerate _ := [headA,bodyA,headB,bodyB,mark true,mark false,restoreA,restoreB,bit,done]
  complete q := by cases q with
    | mark b => cases b <;> decide
    | _ => decide
  instruction q h :=
    match q with
    | .headA => h.src.map fun b => (if b then headA else bodyA, ⟨.pop,save b true,.push b,.stay⟩)
    | .bodyA =>
      match h.width with
      | some _ => h.src.map fun b => (bodyA, ⟨.pop,.pop,.push b,.stay⟩)
      | none => some (headB, ⟨.stay,.stay,.stay,.push false⟩)
    | .headB => h.src.map fun b => (mark b, ⟨.pop,save b true,.stay,.push b⟩)
    | .bodyB =>
      match h.width with
      | some _ => h.src.map fun b => (mark false, ⟨.pop,.pop,.stay,.push b⟩)
      | none => some (restoreA, Arithmetic.idle)
    | .mark m => some (if m then headB else bodyB, ⟨.stay,.stay,.stay,.push true⟩)
    | .restoreA =>
      match h.buf with
      | some b => some (restoreA, ⟨.push b,.stay,.pop,.stay⟩)
      | none => some (restoreB, Arithmetic.idle)
    | .restoreB => h.dst.map fun b => (if b then bit else done, ⟨.stay,.stay,.stay,.pop⟩)
    | .bit => h.dst.map fun b => (restoreB, ⟨.push b,.stay,.stay,.pop⟩)
    | .done => none

def clean (q : State) (xs ys : Tape) : Config State := (q, ⟨xs,[],[],ys⟩)

theorem head_a (k : Nat) (xs w acc ys : Tape) :
    machine.run (k+1) (headA, ⟨unary k ++ xs, w, acc, ys⟩) =
      some (bodyA, ⟨xs, List.replicate k true ++ w, (unary k).reverse ++ acc, ys⟩) := by
  induction k generalizing w acc with
  | zero => rfl
  | succ k ih =>
    rw [show unary (k+1) = true :: unary k by simp [unary,List.replicate_succ],
      List.reverse_cons, List.append_assoc, List.singleton_append, List.replicate_succ',
      List.append_assoc, List.singleton_append]
    exact ih (true :: w) (true :: acc)

theorem body_a (bits xs acc ys : Tape) :
    machine.run (bits.length+1) (bodyA, ⟨bits ++ xs, List.replicate bits.length true, acc, ys⟩) =
      some (headB, ⟨xs, [], bits.reverse ++ acc, false :: ys⟩) := by
  induction bits generalizing acc with
  | nil => rfl
  | cons b bits ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append,
      List.length_cons, List.replicate_succ]
    exact ih (b :: acc)

theorem head_b (k : Nat) (xs w buf acc ys : Tape) :
    machine.run (2*(k+1)) (headB, ⟨unary k ++ xs, w, buf, Frame.encode acc ys⟩) =
      some (bodyB, ⟨xs, List.replicate k true ++ w, buf,
        Frame.encode ((unary k).reverse ++ acc) ys⟩) := by
  induction k generalizing w acc with
  | zero => rfl
  | succ k ih =>
    rw [show unary (k+1) = true :: unary k by simp [unary,List.replicate_succ],
      List.reverse_cons, List.append_assoc, List.singleton_append, List.replicate_succ',
      List.append_assoc, List.singleton_append, Nat.mul_succ]
    exact ih (true :: w) (true :: acc)

theorem body_b (bits xs buf acc ys : Tape) :
    machine.run (2*bits.length+1)
      (bodyB, ⟨bits ++ xs,List.replicate bits.length true,buf,Frame.encode acc ys⟩) =
      some (restoreA, ⟨xs,[],buf,Frame.encode (bits.reverse ++ acc) ys⟩) := by
  induction bits generalizing acc with
  | nil => rfl
  | cons b bits ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      List.replicate_succ, Nat.mul_succ]
    exact ih (b :: acc)

theorem first (a : Nat) (xs ys : Tape) :
    machine.run ((field a).length+1) (clean headA (field a ++ xs) ys) =
      some (headB, ⟨xs,[],(field a).reverse,false :: ys⟩) := by
  have ha := head_a (digits a) (word (digits a) a ++ xs) [] [] ys
  have hb := body_a (word (digits a) a) xs (unary (digits a)).reverse ys
  rw [List.append_nil, List.append_nil] at ha
  rw [length_word] at hb
  rw [show (field a).length + 1 = digits a + 1 + (digits a + 1) by rw [length_field]; omega,
    field, List.append_assoc, List.reverse_append]
  exact machine.run_append ha hb

theorem second (b : Nat) (xs buf ys : Tape) :
    machine.run (2*(field b).length+1) (headB, ⟨field b ++ xs,[],buf,false :: ys⟩) =
      some (restoreA, ⟨xs,[],buf,Frame.encode (field b).reverse ys⟩) := by
  have ha := head_b (digits b) (word (digits b) b ++ xs) [] buf [] ys
  have hb := body_b (word (digits b) b) xs buf (unary (digits b)).reverse ys
  rw [List.append_nil, List.append_nil] at ha
  rw [length_word] at hb
  rw [show 2*(field b).length+1 = 2*(digits b+1)+(2*digits b+1) by rw [length_field]; omega,
    field, List.append_assoc, List.reverse_append]
  exact machine.run_append ha hb

theorem restore_a (bits xs ys : Tape) :
    machine.run (bits.length+1) (restoreA, ⟨xs,[],bits,ys⟩) =
      some (clean restoreB (bits.reverse ++ xs) ys) := by
  induction bits generalizing xs with
  | nil => rfl
  | cons b bits ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih (b :: xs)

theorem restore_b (bits xs ys : Tape) :
    machine.run (2*bits.length+1) (clean restoreB xs (Frame.encode bits ys)) =
      some (clean done (bits.reverse ++ xs) ys) := by
  induction bits generalizing xs with
  | nil => rfl
  | cons b bits ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons, Nat.mul_succ]
    exact ih (b :: xs)

theorem run (a b : Nat) (xs ys : Tape) :
    machine.Halts (2*(field a).length + 4*(field b).length + 4)
      (clean headA (field a ++ (field b ++ xs)) ys)
      (clean done (field b ++ (field a ++ xs)) ys) := by
  have h := machine.run_append (first a (field b ++ xs) ys) (second b xs _ ys)
  have g := machine.run_append h (restore_a _ xs _)
  rw [List.reverse_reverse,List.length_reverse] at g
  have e := machine.run_append g (restore_b _ _ ys)
  rw [List.reverse_reverse,List.length_reverse] at e
  rw [show 2*(field a).length + 4*(field b).length + 4 =
      (field a).length+1 + (2*(field b).length+1) + ((field a).length+1) +
        (2*(field b).length+1) by omega]
  exact ⟨e, rfl⟩

end Swap
end IntervalSums.Machine
