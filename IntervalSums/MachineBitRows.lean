/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineTagPT

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Converting an unframed word to one record per bit -/
namespace IntervalSums.Machine
open Fields SumProgram
namespace BitRows

def machine : Control (Option Bool) where
  enumerate _ := [none,some false,some true]
  complete s := by cases s with
    | none => decide
    | some b => cases b <;> decide
  instruction q h := match q with
    | none => h.src.map fun _ => (some false,⟨.stay,.stay,.stay,.push true⟩)
    | some false => h.src.map fun b => (some true,⟨.pop,.stay,.stay,.push b⟩)
    | some true => some (none,⟨.stay,.stay,.stay,.push false⟩)

def program := SumProgram.seq (Prog.mk _ machine none) Assemble.finish

def code (x : Tape) := table (fun b => [b]) x

theorem emit (x y : Tape) :
    machine.run (3*x.length) (none,streams x y) =
      some (none,streams [] ((code x).reverse ++ y)) := by
  induction x generalizing y with
  | nil => rfl
  | cons b x ih =>
    rw [show code (b::x) = [true,b,false] ++ code x by rfl, List.reverse_append,
      List.append_assoc,List.length_cons,Nat.mul_succ]
    exact ih (false :: b :: true :: y)

theorem run (x : Tape) : Runs program (6*x.length+1) x [] (code x) [] := by
  have a := emit x []
  rw [List.append_nil] at a
  have r : Runs ⟨_,machine,none⟩ (3*x.length) x [] [] (code x).reverse :=
    ⟨_,Nat.le_refl _,none,a,rfl⟩
  have h : (code x).length = 3*x.length := by
    clear a r
    induction x with
    | nil => rfl
    | cons b x ih =>
      rw [show code (b::x) = [true,b,false] ++ code x by rfl, List.length_append,ih]
      simp [Nat.mul_succ,Nat.add_comm]
  exact (r.seq (Assemble.finish_run (code x))).mono (by omega)

end BitRows

theorem PT.bitRows {ι : Type} {R : ι → Nat} {x y : ι → Tape} (h : PT R x y) :
    PT R x (fun i => table (fun b => [b]) (y i)) :=
  h.comp ⟨h.output,BitRows.program,_,(h.output.scale 6).inc 1,fun _ => BitRows.run _⟩

end IntervalSums.Machine
