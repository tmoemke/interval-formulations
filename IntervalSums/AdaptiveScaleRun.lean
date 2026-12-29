/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AdaptiveScaleTapes

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# A single four-tape program for a sequence of restrictions and changes

An overflow sets a persistent flag. For the time bound, every command must
keep the accumulator small even if that flag is set. This bound uses only
the syntax of commands. The program can therefore process arbitrary lists
without certificates or upper bounds on the heights of intermediate sums.
-/
namespace IntervalSums.AdaptiveScale
open Machine

variable {n K : ℕ}

private theorem side_bound (v : Side) (n K : ℕ) (L δ s t : ℚ) :
    ∀ r ∈ v.send n K L δ s t, r ≤ n := by
  intro r hr
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hr
  by_contra! h
  obtain ⟨u,hu,hn,_⟩ := (lt_width _ _ _ _).mp h
  exact ((v.complete n L δ s t).bounded u hu).not_gt hn

private theorem clipped_bound (a n : ℕ) (l : List ℕ) :
    ∀ r ∈ clip a n l, r ≤ n := by
  intro r hr
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hr
  exact min_le_left _ _

theorem Command.bounded (v : Command) (c : Code) (hl : c.left.length = K)
    (hr : c.right.length = K) :
    let d := v.result c
    d.represents K (d.decode v.m) := by
  intro d
  have h : (d.left.length = K ∧ ∀ r ∈ d.left, r ≤ v.m) ∧
      (d.right.length = K ∧ ∀ r ∈ d.right, r ≤ v.m) := by
    dsimp only [d,result]
    split
    · refine ⟨⟨?_,side_bound _ _ _ _ _ _ _⟩,⟨?_,side_bound _ _ _ _ _ _ _⟩⟩ <;>
        simp [raised,update,Side.send,encode,hl]
    · refine ⟨⟨?_,clipped_bound _ _ _⟩,⟨?_,clipped_bound _ _ _⟩⟩ <;>
        simp [child,Code.slice,clip,hl,hr]
  exact ⟨⟨h.1.1,h.1.2,fun _ => rfl⟩,
    ⟨h.2.1,h.2.2,fun j => by simp only [Code.decode,Function.comp_apply,Fin.rev_rev]⟩⟩

structure Acc where
  bad : Bool
  code : Code

namespace Acc

def tape (a : Acc) := Frame.encode [a.bad] a.code.tape

def start (K : ℕ) : Acc := ⟨false,zero K⟩

def act (a : Acc) (v : Command) : Acc :=
  ⟨if a.bad then true else v.reject a.code, v.result a.code⟩

def run (K : ℕ) (l : List Command) := l.foldl act (start K)

theorem snoc (K : ℕ) (l : List Command) (v : Command) :
    run K (l ++ [v]) = act (run K l) v := by
  simp [run,List.foldl_append]

theorem act_pt {ι : Type} {R : ι → ℕ} {x : ι → Tape}
    {v : ι → Command} {a : ι → Acc}
    (hv : PT R x (fun i => (v i).tape)) (ha : PT R x (fun i => (a i).tape)) :
    PT R x (fun i => ((a i).act (v i)).tape) := by
  unfold tape at ha
  obtain ⟨hr,hc⟩ := Command.pt hv ha.right
  have hp := ha.left.ite (PT.const ha.input [true]) hr
  exact (hp.eq (z := fun i => [((a i).act (v i)).bad])
    (fun i => by cases he : (a i).bad <;> simp [he,act])).pair hc

theorem bound (K D : ℕ) (l : List Command) (hd : 1 ≤ D)
    (hm : ∀ v ∈ l, digits v.m ≤ D) :
    let a := run K l
    a.code.left.length = K ∧ a.code.right.length = K ∧
    a.tape.length ≤ 3*K*(4*D+3)+4 := by
  have h {n : ℕ} (a : Acc) (x : Profile n) (hc : a.code.represents K x)
      (hx : digits n ≤ D) :
      a.code.left.length = K ∧ a.code.right.length = K ∧
        a.tape.length ≤ 3*K*(4*D+3)+4 := by
    refine ⟨hc.1.length,hc.2.length,?_⟩
    have hu := (Code.correct hc).2
    have hh := Nat.mul_le_mul_left (3*K) (show 4*digits n+3 ≤ 4*D+3 by omega)
    rw [tape,Frame.length_encode,List.length_singleton]
    omega
  induction l using List.reverseRecOn with
  | nil => exact h _ (.empty 0) (zero_correct K 0) hd
  | append_singleton l v ih =>
    rw [snoc]
    have hi := ih (fun w hw => hm w (List.mem_append_left _ hw))
    exact h _ _ (v.bounded _ hi.1 hi.2.1) (hm v (by simp))

end Acc

structure Run where
  init : Init
  ops : List Command

namespace Run

def input (v : Run) := Frame.encode v.init.input (table Command.tape v.ops)
def cost (v : Run) := v.input.length + v.init.levels
def state (v : Run) (k : ℕ) := (Acc.run v.init.levels (v.ops.take k)).tape
def output (v : Run) := (Acc.run v.init.levels v.ops).tape

theorem state_bound (v : Run) (k : ℕ) :
    (v.state k).length ≤ 3*v.cost*(4*(v.cost+1)+3)+4 := by
  have h (w) (hw : w ∈ v.ops.take k) : digits w.m ≤ v.cost+1 := by
    have hu := entry_length Command.tape (List.mem_of_mem_take hw)
    rw [Command.tape] at hu
    rw [Frame.length_encode,length_field] at hu
    rw [cost,input,Frame.length_encode]
    omega
  have ha := Acc.bound v.init.levels (v.cost+1) (v.ops.take k) (by omega) h
  exact ha.2.2.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))) _)

theorem pt : PT cost input output := by
  have hb : Short cost input := (Bound.base _).mono (fun _ => Nat.le_add_right _ _)
  have hk : Bound cost (fun v => v.init.cost) := (Bound.base _).mono (fun v => by
    simp only [cost,input,Frame.length_encode,Init.cost]
    omega)
  have z := PT.id hb
  unfold input at z
  have hi := z.left.comp ((Init.pt.pull init).relax hk)
  have h0 : PT cost input (fun v => v.state 0) :=
    (PT.const hb [false]).pair hi
  have h := z.right
  have hs : Short (fun w : StepIndex ops => cost w.1) (fun w => state w.1 w.2.val) := by
    have b := Bound.base (fun w : StepIndex ops => cost w.1)
    exact (((b.scale 3).mul (((b.inc 1).scale 4).inc 3)).inc 4).mono
      (fun w => state_bound w.1 w.2.val)
  have hz := PT.id (h.localInput.left.output.pair hs)
  have step := Acc.act_pt hz.left (a := fun w : StepIndex ops =>
    Acc.run w.1.init.levels (w.1.ops.take w.2.val)) hz.right
  have u := h.fold state h0 (step.eq (fun w => by
    simp only [state,List.take_succ_eq_append_getElem w.2.isLt,Acc.snoc,record]))
  exact u.eq (fun v => by simp [state,output])

theorem tapes : Tapes cost input output := pt.tapes

end Run
end IntervalSums.AdaptiveScale

