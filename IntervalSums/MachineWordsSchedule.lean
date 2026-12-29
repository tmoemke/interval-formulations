/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineWords

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Generating a counter decoding schedule

The input gives the symbol width, number of rows per rank and number of
ranks in unary, followed by the candidate bits. A first loop builds a
reversed rank schedule by copying the width for every row. A second loop
copies it to the destination once per rank. Neither loop inspects the
candidate bits. Both use a spare stack for restoring the copied bits.
-/
namespace IntervalSums.Machine.Words.Schedule
open Fields SumProgram

def copies (a : Tape) (n : Nat) := (List.replicate n a).flatten

theorem copies_succ (a : Tape) (n : Nat) :
    copies a (n+1) = a ++ copies a n := by
  simp [copies, List.replicate_succ]

theorem copies_succ' (a : Tape) (n : Nat) :
    copies a (n+1) = copies a n ++ a := by
  simp [copies, List.replicate_succ']

@[simp] theorem length_copies (a : Tape) (n : Nat) :
    (copies a n).length = n * a.length := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    rw [copies_succ',List.length_append,ih,Nat.succ_mul]

def item (w : Nat) := true :: unary w
def rows (w n : Nat) := copies (item w) n ++ [false]
def commands (w n j : Nat) := copies (rows w n) j

@[simp] theorem length_rows (w n : Nat) : (rows w n).length = n*(w+2)+1 := by
  simp [rows,item]

theorem rows_succ (w n : Nat) :
    rows w (n+1) = true :: (unary w ++ rows w n) := by
  simp only [rows,copies_succ,item,List.append_assoc,List.cons_append]

theorem commands_succ (w n j : Nat) :
    commands w n (j+1) = rows w n ++ commands w n j := copies_succ _ _

def input (w n j : Nat) (x : Tape) := unary w ++ (unary n ++ (unary j ++ x))

inductive Phase where
  | width | row | writeWidth | resetWidth | clearWidth
  | rank | writeRank | resetRank | clearRank | done
  deriving DecidableEq, Repr

open Phase

def machine : Control Phase where
  enumerate _ := [width,row,writeWidth,resetWidth,clearWidth,rank,writeRank,resetRank,clearRank,done]
  complete s := by cases s <;> decide
  instruction q h :=
    match q with
    | .width => h.src.map fun b => if b then (.width,⟨.pop,.push true,.stay,.stay⟩)
        else (.row,⟨.pop,.stay,.stay,.stay⟩)
    | .row => h.src.map fun b => if b then (.writeWidth,⟨.pop,.stay,.push true,.stay⟩)
        else (.clearWidth,⟨.pop,.stay,.push false,.stay⟩)
    | .writeWidth =>
      match h.width with
      | some b => some (.writeWidth,⟨.stay,.pop,.push b,.push b⟩)
      | none => some (.resetWidth,⟨.stay,.stay,.push false,.stay⟩)
    | .resetWidth =>
      match h.dst with
      | some b => some (.resetWidth,⟨.stay,.push b,.stay,.pop⟩)
      | none => some (.row,⟨.stay,.stay,.stay,.stay⟩)
    | .clearWidth =>
      match h.width with
      | some _ => some (.clearWidth,⟨.stay,.pop,.stay,.stay⟩)
      | none => some (.rank,⟨.stay,.stay,.stay,.stay⟩)
    | .rank => h.src.map fun b => if b then (.writeRank,⟨.pop,.stay,.stay,.stay⟩)
        else (.clearRank,⟨.pop,.stay,.stay,.stay⟩)
    | .writeRank =>
      match h.buf with
      | some b => some (.writeRank,⟨.stay,.push b,.pop,.push b⟩)
      | none => some (.resetRank,⟨.stay,.stay,.stay,.stay⟩)
    | .resetRank =>
      match h.width with
      | some b => some (.resetRank,⟨.stay,.pop,.push b,.stay⟩)
      | none => some (.rank,⟨.stay,.stay,.stay,.stay⟩)
    | .clearRank =>
      match h.buf with
      | some _ => some (.clearRank,⟨.stay,.stay,.pop,.stay⟩)
      | none => some (.done,⟨.stay,.stay,.stay,.stay⟩)
    | .done => none

def program : Prog := ⟨Phase,machine,width⟩

def ticks (w : Nat) := List.replicate w true

theorem ticks_succ (w : Nat) : ticks (w+1) = true :: ticks w := List.replicate_succ
theorem ticks_succ' (w : Nat) : ticks (w+1) = ticks w ++ [true] := List.replicate_succ'

theorem width_run (w : Nat) (x t : Tape) :
    machine.run (w+1) (width,⟨unary w ++ x,t,[],[]⟩) =
      some (row,⟨x,ticks w ++ t,[],[]⟩) := by
  induction w generalizing t with
  | zero => rfl
  | succ w ih =>
    rw [unary_succ,List.cons_append,ticks_succ',List.append_assoc,List.singleton_append]
    exact ih (true :: t)


theorem writeWidth_run (w : Nat) (x b d : Tape) :
    machine.run (w+1) (writeWidth,⟨x,ticks w,b,d⟩) =
      some (resetWidth,⟨x,[],false :: (ticks w ++ b),ticks w ++ d⟩) := by
  induction w generalizing b d with
  | zero => rfl
  | succ w ih =>
    conv => lhs; rw [ticks_succ]
    rw [ticks_succ' w, List.append_assoc, List.append_assoc, List.singleton_append,
      List.singleton_append]
    exact ih (true :: b) (true :: d)

theorem resetWidth_run (w : Nat) (x t b : Tape) :
    machine.run (w+1) (resetWidth,⟨x,t,b,ticks w⟩) =
      some (row,⟨x,ticks w ++ t,b,[]⟩) := by
  induction w generalizing t with
  | zero => rfl
  | succ w ih =>
    conv => lhs; rw [ticks_succ]
    rw [ticks_succ',List.append_assoc,List.singleton_append]
    exact ih (true :: t)

theorem clearWidth_run (w : Nat) (x b : Tape) :
    machine.run (w+1) (clearWidth,⟨x,ticks w,b,[]⟩) =
      some (rank,⟨x,[],b,[]⟩) := by
  induction w with
  | zero => rfl
  | succ w ih => rw [ticks_succ]; exact ih

theorem one_row (w : Nat) (x b : Tape) :
    machine.run (2*w+3) (row,⟨true :: x,ticks w,b,[]⟩) =
      some (row,⟨x,ticks w,(item w).reverse ++ b,[]⟩) := by
  have wr := writeWidth_run w x (true :: b) []
  rw [List.append_nil] at wr
  have re := resetWidth_run w x [] (false :: (ticks w ++ true :: b))
  rw [List.append_nil] at re
  have h := machine.run_append wr re
  rw [item,List.reverse_cons,unary,List.reverse_append,List.reverse_replicate,
    List.append_assoc, List.append_assoc,List.singleton_append,
    show 2*w+3 = (w+1+(w+1))+1 by omega]
  exact h

theorem rows_run (w n : Nat) (x b : Tape) :
    machine.run (n*(2*w+3)+1) (row,⟨unary n ++ x,ticks w,b,[]⟩) =
      some (clearWidth,⟨x,ticks w,(rows w n).reverse ++ b,[]⟩) := by
  induction n generalizing b with
  | zero => rw [Nat.zero_mul]; rfl
  | succ n ih =>
    have step := machine.run_append (one_row w (unary n ++ x) b)
      (ih ((item w).reverse ++ b))
    rw [unary_succ,List.cons_append,Nat.succ_mul,show n*(2*w+3)+(2*w+3)+1 =
      (2*w+3)+(n*(2*w+3)+1) by omega]
    have hr : rows w (n+1) = item w ++ rows w n := rows_succ w n
    rw [hr,List.reverse_append,List.append_assoc]
    exact step

theorem writeRank_run (a x t y : Tape) :
    machine.run (a.length+1) (writeRank,⟨x,t,a,y⟩) =
      some (resetRank,⟨x,a.reverse ++ t,[],a.reverse ++ y⟩) := by
  induction a generalizing t y with
  | nil => rfl
  | cons b a ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (b :: t) (b :: y)

theorem resetRank_run (a x t y : Tape) :
    machine.run (a.length+1) (resetRank,⟨x,a,t,y⟩) =
      some (rank,⟨x,[],a.reverse ++ t,y⟩) := by
  induction a generalizing t with
  | nil => rfl
  | cons b a ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (b :: t)

theorem clearRank_run (a x y : Tape) :
    machine.run (a.length+1) (clearRank,⟨x,[],a,y⟩) =
      some (Phase.done,streams x y) := by
  induction a with
  | nil => rfl
  | cons b a ih => exact ih


theorem one_rank (a x y : Tape) :
    machine.run (2*a.length+3) (rank,⟨true :: x,[],a.reverse,y⟩) =
      some (rank,⟨x,[],a.reverse,a ++ y⟩) := by
  have wr := writeRank_run a.reverse x [] y
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at wr
  have re := resetRank_run a x [] (a ++ y)
  rw [List.append_nil] at re
  have h := machine.run_append wr re
  rw [show 2*a.length+3=(a.length+1+(a.length+1))+1 by omega]
  exact h

theorem ranks_run (j : Nat) (a x y : Tape) :
    machine.run (j*(2*a.length+3)+1) (rank,⟨unary j ++ x,[],a.reverse,y⟩) =
      some (clearRank,⟨x,[],a.reverse,copies a j ++ y⟩) := by
  induction j generalizing y with
  | zero => rw [Nat.zero_mul]; rfl
  | succ j ih =>
    rw [unary_succ,List.cons_append,copies_succ',List.append_assoc,Nat.succ_mul,
      show j*(2*a.length+3)+(2*a.length+3)+1=(2*a.length+3)+(j*(2*a.length+3)+1) by omega]
    exact machine.run_append (one_rank a (unary j ++ x) y) (ih (a ++ y))

def cost (w n j : Nat) :=
  w+1+(n*(2*w+3)+1)+(w+1)+(j*(2*(n*(w+2)+1)+3)+1)+(n*(w+2)+1+1)

theorem run (w n j : Nat) (x : Tape) :
    Runs program (cost w n j) (input w n j x) [] x (commands w n j) := by
  have h₀ := width_run w (unary n ++ (unary j ++ x)) []
  rw [List.append_nil] at h₀
  have h₁ := rows_run w n (unary j ++ x) []
  rw [List.append_nil] at h₁
  have h₂ := clearWidth_run w (unary j ++ x) (rows w n).reverse
  have h₃ := ranks_run j (rows w n) x []
  rw [List.append_nil,length_rows] at h₃
  have h₄ := clearRank_run (rows w n).reverse x (commands w n j)
  rw [List.length_reverse,length_rows] at h₄
  have h := machine.run_append (machine.run_append
    (machine.run_append (machine.run_append h₀ h₁) h₂) h₃) h₄
  exact ⟨_,Nat.le_refl _,Phase.done,h,rfl⟩

end IntervalSums.Machine.Words.Schedule
