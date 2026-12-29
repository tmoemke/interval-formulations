/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineTreeSolve
public import IntervalSums.MachinePathEdges
public import IntervalSums.EnumerateRecovery

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Recovering the word from the optimal derivation

Store an emitted position and letter as one record. The records in a
tree occur in preorder. To print the solution, scan for the records of
each position in order. This also handles a move emitting no letter.
-/
namespace IntervalSums.Machine.TreeDP
open Protocol Ordinary

abbrev Mark := Nat × Tape
def mark := pairKey ticks (id : Tape → Tape)
def select (i : Nat) (m : Mark) : Tape :=
  if m.1 = i then Frame.encode m.2 [] else []
def atPosition (l : List Mark) (i : Nat) := l.flatMap (select i)

variable {ι : Type} {R n j : ι → Nat} {x : ι → Tape} {l : ι → List Mark}

theorem select_pt (h : PT R x (fun i => table mark (l i)))
    (g : PT R x (fun i => ticks (j i))) :
    PT R x (fun i => atPosition (l i) (j i)) := by
  have z := h.localInput
  have cmp := z.left.left.same (z.right.comp (g.pull (fun v : StepIndex l => v.1)))
  have bit := cmp.eq (z := fun v => [decide ((record l v).1 = j v.1)]) (by
    intro v
    have e : ∀ a b, ticks a = ticks b ↔ a = b := by
      intro a b
      exact ⟨fun h => by simpa using congrArg List.length h,fun h => h ▸ rfl⟩
    simp only [List.cons.injEq,and_true]
    apply Bool.eq_iff_iff.mpr
    simp [e])
  apply h.collect (fun i => select (j i))
  have no := PT.const bit.input []
  exact (bit.ite (z.left.right.pair no) no).eq (fun v => by
    simp only [select,id_eq,decide_eq_true_eq])

def orderWord (n : Nat) (l : List Mark) :=
  (List.finRange n).flatMap (fun i => atPosition l i.val)

theorem order_pt (h : PT R x (fun i => table mark (l i)))
    (hn : PT R x (fun i => ticks (n i))) :
    PT R x (fun i => orderWord (n i) (l i)) := by
  have ls := Path.Counter.range_fin_pt ticks (Words.Lists.range_pt hn)
  have z := ls.localInput
  exact ls.collect (fun i v => atPosition (l i) v.val)
    (select_pt (z.right.comp (h.pull (fun j : StepIndex (fun i => List.finRange (n i)) => j.1))) z.left)

section
variable {n H D m : Nat} {S A I Z : Type}
    {P : Instance n A S I Z} {X : Fin n → A → ℕ} {δ : ℝ} {W : Decorated.Rules (Tag n m)}
    (e : A → Tape)
local notation "T" => Decorated.Tuple P X δ H D W

def marks : Move n A → List Mark
  | .take i a => [(i.val,e a)]
  | _ => []

def send (t : T) := table mark (marks e (move (Decorated.base t)))

def messages : Flow.Tree T → List Mark
  | .leaf t => marks e (move (Decorated.base t))
  | .unary t y => marks e (move (Decorated.base t)) ++ messages y
  | .split t y z => marks e (move (Decorated.base t)) ++ (messages y ++ messages z)

theorem emit_eq (t : Flow.Tree T) :
    emit (send e) t = table mark (messages e t) := by
  induction t <;> simp only [emit,send,messages,table_append, *]

theorem mark_letter (i : Fin n) (u : Move n A) :
    atPosition (marks e u) i.val = table e (Enumerate.letter i u) := by
  cases u <;> simp [marks,Enumerate.letter,atPosition,select,Fin.val_inj]
  split <;> rfl

theorem collect_eq (i : Fin n) (t : Flow.Tree T) :
    atPosition (messages e t) i.val = table e (Enumerate.collect i t) := by
  have he (a b : List Mark) :
      atPosition (a ++ b) i.val = atPosition a i.val ++ atPosition b i.val :=
    List.flatMap_append
  induction t <;> simp only [messages,Enumerate.collect,table_append,mark_letter, *]

theorem word_eq {a : Word n A} {t : Flow.Tree T}
    (hv : ∀ f, (Decorated.forget t).total (Ordinary.emit f) = ∑ i, f i (a i)) :
    orderWord n (messages e t) = table e (List.ofFn a) := by
  rw [orderWord,table_flat,List.ofFn_eq_map,List.flatMap_map]
  apply congrArg (fun f => (List.finRange n).flatMap f)
  funext i
  rw [collect_eq,Enumerate.collect_eq hv]
  rfl

end
end IntervalSums.Machine.TreeDP
