/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineTabulatePT

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Literal bits and equality of arbitrary records
-/
namespace IntervalSums.Machine
open Fields SumProgram

namespace Tag

def encode (x : Tape) := x.flatMap fun b => [false,b]

def machine : Control Bool where
  enumerate _ := [false,true]
  complete s := by cases s <;> decide
  instruction q h := if q then h.src.map fun b => (false,⟨.pop,.stay,.stay,.push b⟩)
    else h.src.map fun _ => (true,⟨.stay,.stay,.stay,.push false⟩)

def program := SumProgram.seq (Prog.mk Bool machine false) Assemble.finish

theorem emit (x y : Tape) :
    machine.run (2*x.length) (false,streams x y) =
      some (false,streams [] ((encode x).reverse ++ y)) := by
  induction x generalizing y with
  | nil => rfl
  | cons b x ih =>
    rw [show encode (b::x) = [false,b] ++ encode x by rfl, List.reverse_append,
      List.append_assoc,List.length_cons,Nat.mul_succ]
    exact ih (b :: false :: y)

theorem run (x : Tape) : Runs program (4*x.length+1) x [] (encode x) [] := by
  have a := emit x []
  rw [List.append_nil] at a
  have r : Runs ⟨Bool,machine,false⟩ (2*x.length) x [] [] (encode x).reverse :=
    ⟨_,Nat.le_refl _,false,a,rfl⟩
  have h : (encode x).length = 2*x.length := by
    clear a r
    induction x with
    | nil => rfl
    | cons b x ih =>
      rw [show encode (b::x) = false :: b :: encode x from rfl, List.length_cons,
        List.length_cons,ih,List.length_cons,Nat.mul_succ]
  exact (r.seq (Assemble.finish_run (encode x))).mono (by omega)

end Tag

namespace Same

def machine : Control (Option Bool) where
  enumerate _ := [none,some false,some true]
  complete s := by cases s with
    | none => decide
    | some b => cases b <;> decide
  instruction q h := q.map fun ok => match h.src,h.dst with
    | none,none => (none, ⟨.push ok,.stay,.stay,.stay⟩)
    | a,b => (some (ok && a == b), ⟨.pop,.stay,.stay,.pop⟩)

def program : Prog := ⟨_,machine,some true⟩

theorem compare (x y : Tape) (v : Bool) :
    machine.run (max x.length y.length + 1) (some v,streams x y) =
      some (none,streams [v && (x == y)] []) := by
  induction x generalizing y v with
  | nil =>
    induction y generalizing v with
    | nil => cases v <;> rfl
    | cons b y ih =>
      rw [List.length_nil,List.length_cons,Nat.zero_max]
      simp only [List.length_nil,Nat.zero_max] at ih
      cases v <;> exact ih false
  | cons a x ih =>
    cases y with
    | nil =>
      rw [List.length_cons,List.length_nil,Nat.max_zero]
      have h := ih [] false
      rw [List.length_nil,Nat.max_zero,Bool.false_and] at h
      cases v <;> exact h
    | cons b y =>
      rw [List.length_cons,List.length_cons,show max (x.length+1) (y.length+1) =
        max x.length y.length + 1 by omega]
      have h := ih y (v && (a == b))
      rw [Bool.and_assoc] at h
      exact h

theorem run (x y : Tape) : Runs program (x.length+y.length+1) x y [x == y] [] := by
  have h := compare x y true
  rw [Bool.true_and] at h
  exact ⟨max x.length y.length + 1,by omega,none,h,rfl⟩

end Same
variable {ι : Type} {R : ι → Nat} {x y z : ι → Tape}

theorem PT.tag (h : PT R x y) : PT R x (fun i => Tag.encode (y i)) :=
  h.comp ⟨h.output,Tag.program,_,(h.output.scale 4).inc 1,fun _ => Tag.run _⟩

theorem PT.same (h : PT R x y) (g : PT R x z) : PT R x (fun i => [y i == z i]) :=
  h.binary g Same.program ((h.output.add g.output).inc 1) (fun _ => Same.run _ _)

end IntervalSums.Machine
