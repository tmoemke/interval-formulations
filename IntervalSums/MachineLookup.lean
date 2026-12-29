/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineFields

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reading a matrix entry by a single scan

The input stack holds a list of rows of signed rational fields. The
destination initially holds two unary indices, row first. To skip a row,
place its width on top of the remaining indices, ending in a zero bit.
The field parser sees an arbitrary destination underneath it. No control
state stores a size, an index or a rational number.

On success the machine consumes both indices, delivers the selected
field on top of the destination and leaves all unread fields on the
input. Both auxiliary stacks are empty again.
-/
namespace IntervalSums.Machine.Lookup

open Fields

inductive Job where
  | row
  | col
  | fetch
  deriving DecidableEq, Repr

def mode : Job → Mode
  | .row | .col => Fields.skip
  | .fetch => Fields.copy

inductive State where
  | outer
  | seekRow
  | markRow
  | countRow
  | next
  | selectedRow
  | seekCol
  | sub (j : Job) (q : Phase)
  deriving DecidableEq, Repr

open State

def returnTo : Job → Option (State × Four Op)
  | .row => some (.next, ⟨.stay,.stay,.stay,.stay⟩)
  | .col => some (.seekCol, ⟨.stay,.stay,.stay,.stay⟩)
  | .fetch => none

def machine : Control State where
  enumerate _ := [outer, seekRow, markRow, countRow, .next, selectedRow, seekCol] ++
    (fields Fields.skip).states.map (sub .row) ++
    (fields Fields.skip).states.map (sub .col) ++
    (fields Fields.skip).states.map (sub .fetch)
  complete s := by
    cases s with
    | sub j q => cases j <;> cases q with
      | header b | body b => cases b <;> decide
      | _ => decide
    | _ => decide
  instruction q h :=
    match q with
    | .outer => h.src.map (fun b =>
        (if b then .outer else .seekRow, ⟨.pop,.stay,.stay,.stay⟩))
    | .seekRow => h.dst.map (fun b =>
        (if b then .markRow else .selectedRow, ⟨.stay,.stay,.stay,.pop⟩))
    | .markRow => some (.countRow, ⟨.stay,.stay,.stay,.push false⟩)
    | .countRow => h.src.map (fun b =>
        (if b then .countRow else .next, ⟨.pop,.stay,.stay,save b true⟩))
    | .next => h.dst.map (fun b =>
        (if b then .sub .row .sign else .seekRow, ⟨.stay,.stay,.stay,.pop⟩))
    | .selectedRow => h.src.map (fun b =>
        (if b then .selectedRow else .seekCol, ⟨.pop,.stay,.stay,.stay⟩))
    | .seekCol => h.dst.map (fun b =>
        (if b then .sub .col .sign else .sub .fetch .sign, ⟨.stay,.stay,.stay,.pop⟩))
    | .sub j q =>
        match (fields (mode j)).instruction q h with
        | some (q', ops) => some (.sub j q', ops)
        | none => if q = .done then returnTo j else none

def clean (q : State) (x y : Tape) : Config State := (q, ⟨x, [], [], y⟩)
def lift (j : Job) (c : Config Phase) : Config State := (sub j c.1, c.2)

/-- A subroutine invocation reuses every transition, including its cost. -/
theorem sub_run (j : Job) {t : Nat} {x y : Config Phase}
    (h : (fields (mode j)).run t x = some y) :
    machine.run t (lift j x) = some (lift j y) := by
  induction t generalizing x with
  | zero =>
    have e : x = y := Option.some.inj h
    rw [e]; rfl
  | succ t ih =>
    rw [Control.run] at h ⊢
    obtain ⟨x',e,hx⟩ := Option.bind_eq_some_iff.mp h
    have e' : machine.step (lift j x) = some (lift j x') := by
      rw [Control.step] at e
      cases hi : (fields (mode j)).instruction x.1 (heads x.2) with
      | none => rw [hi] at e; contradiction
      | some qr =>
        obtain ⟨q,ops⟩ := qr
        rw [hi, Option.map_some, Option.some.injEq] at e
        subst x'
        change Option.map (fun i : State × Four Op => (i.1, applyOps i.2 x.2))
          (match (fields (mode j)).instruction x.1 (heads x.2) with
          | some (q', ops') => some (sub j q', ops')
          | none => if x.1 = .done then returnTo j else none) = _
        rw [hi]
        rfl
    rw [e',Option.bind_some]
    exact ih hx

theorem outer_run (n : Nat) (xs y : Tape) :
    machine.run (n+1) (clean outer (unary n ++ xs) y) = some (clean seekRow xs y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show unary (n+1) = true :: unary n by simp [unary, List.replicate_succ]]
    exact ih

theorem selected_run (n : Nat) (xs y : Tape) :
    machine.run (n+1) (clean selectedRow (unary n ++ xs) y) =
      some (clean seekCol xs y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show unary (n+1) = true :: unary n by simp [unary, List.replicate_succ]]
    exact ih

theorem count_run (n : Nat) (xs y : Tape) :
    machine.run (n+1) (clean countRow (unary n ++ xs) y) =
      some (clean .next xs (List.replicate n true ++ y)) := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [show unary (n+1) = true :: unary n by simp [unary, List.replicate_succ],
      List.replicate_succ',List.append_assoc,List.singleton_append]
    exact ih (true :: y)

theorem skip_row_bit (x : Rat) (xs y : Tape) :
    machine.run ((ratField x).length + 5)
      (clean .next (ratField x ++ xs) (true :: y)) = some (clean .next xs y) := by
  have h := sub_run .row (skip_rat x xs y).1
  have h' : machine.run 1 (lift .row (Fields.clean .done xs y)) =
      some (clean .next xs y) := rfl
  have done := machine.run_append h h'
  exact done

theorem skip_col_bit (x : Rat) (xs y : Tape) :
    machine.run ((ratField x).length + 5)
      (clean seekCol (ratField x ++ xs) (true :: y)) = some (clean seekCol xs y) := by
  have h := sub_run .col (skip_rat x xs y).1
  have h' : machine.run 1 (lift .col (Fields.clean .done xs y)) =
      some (clean seekCol xs y) := rfl
  have done := machine.run_append h h'
  exact done

theorem fetch (x : Rat) (xs y : Tape) :
    machine.run (2*(ratField x).length + 4)
      (clean seekCol (ratField x ++ xs) (false :: y)) =
        some (clean (sub .fetch .done) xs (ratField x ++ y)) :=
  sub_run .fetch (copy_rat x xs y).1

def cells (r : List Rat) := r.flatMap ratField
def row (r : List Rat) := Codec.rat.list.encode r
def rows (rs : List (List Rat)) := rs.flatMap row
def encoded (rs : List (List Rat)) := Codec.rat.list.list.encode rs

theorem unary_succ (n : Nat) : unary (n+1) = true :: unary n := by
  simp [unary, List.replicate_succ]

theorem next_run (r : List Rat) (xs y : Tape) :
    machine.run ((cells r).length + 5*r.length + 1)
      (clean .next (cells r ++ xs) (unary r.length ++ y)) =
        some (clean seekRow xs y) := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    rw [show cells (a::r) = ratField a ++ cells r from List.flatMap_cons,
      List.append_assoc, List.length_cons, unary_succ, List.cons_append, List.length_append]
    rw [show (ratField a).length + (cells r).length + 5 * r.length.succ + 1 =
        ((ratField a).length + 5) + ((cells r).length + 5*r.length + 1) by omega]
    exact machine.run_append (skip_row_bit a _ _) ih

theorem col_run (r : List Rat) (xs y : Tape) :
    machine.run ((cells r).length + 5*r.length)
      (clean seekCol (cells r ++ xs) (unary r.length ++ y)) =
        some (clean seekCol xs (false :: y)) := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    rw [show cells (a::r) = ratField a ++ cells r from List.flatMap_cons,
      List.append_assoc, List.length_cons, unary_succ, List.cons_append, List.length_append]
    rw [show (ratField a).length + (cells r).length + 5 * r.length.succ =
        ((ratField a).length + 5) + ((cells r).length + 5*r.length) by omega]
    exact machine.run_append (skip_col_bit a _ _) ih

theorem row_run (r : List Rat) (xs y : Tape) :
    machine.run ((row r).length + 5*r.length + 3)
      (clean seekRow (row r ++ xs) (true :: y)) = some (clean seekRow xs y) := by
  have c := count_run r.length (cells r ++ xs) (false :: y)
  rw [show List.replicate r.length true ++ false :: y = unary r.length ++ y by
    rw [unary, List.append_assoc, List.singleton_append]] at c
  have h := machine.run_append c (next_run r xs y)
  rw [show row r = unary r.length ++ cells r from rfl, List.length_append,
    length_unary, List.append_assoc]
  rw [show r.length + 1 + (cells r).length + 5*r.length + 3 =
      (r.length + 1 + ((cells r).length + 5*r.length + 1)) + 2 by omega]
  exact h

theorem rows_run (rs : List (List Rat)) (xs y : Tape) :
    ∃ t ≤ 6 * (rows rs).length, machine.run t
      (clean seekRow (rows rs ++ xs) (unary rs.length ++ y)) =
        some (clean seekRow xs (false :: y)) := by
  induction rs with
  | nil => exact ⟨0, Nat.zero_le _, rfl⟩
  | cons r rs ih =>
    obtain ⟨t,ht,h⟩ := ih
    rw [show rows (r::rs) = row r ++ rows rs from List.flatMap_cons,
      List.append_assoc, List.length_cons, unary_succ, List.cons_append, List.length_append]
    refine ⟨_, ?_, machine.run_append (row_run r _ _) h⟩
    rw [show row r = unary r.length ++ cells r from rfl, List.length_append, length_unary]
    omega

theorem enter_selected (r : List Rat) (xs y : Tape) :
    machine.run (r.length+2) (clean seekRow (row r ++ xs) (false :: y)) =
      some (clean seekCol (cells r ++ xs) y) := by
  rw [show row r = unary r.length ++ cells r from rfl, List.append_assoc]
  exact selected_run r.length _ _

/-- The selected entry is specified by the rows and columns preceding it.
All later columns and rows stay on the input. The sixfold bound depends only
on the encoded matrix, even in the presence of arbitrary suffixes. -/
theorem lookup (above : List (List Rat)) (left : List Rat) (x : Rat)
    (right : List Rat) (below : List (List Rat)) (xs ys : Tape) :
    let a := encoded (above ++ (left ++ x :: right) :: below)
    ∃ t ≤ 6 * a.length, machine.Halts t
      (clean outer (a ++ xs) (unary above.length ++ (unary left.length ++ ys)))
      (clean (sub .fetch .done) (cells right ++ (rows below ++ xs)) (ratField x ++ ys)) := by
  let r := left ++ x :: right
  let rs := above ++ r :: below
  let y := unary left.length ++ ys
  let suffix := rows below ++ xs
  have ha : encoded rs =
      unary rs.length ++ (rows above ++ (row r ++ rows below)) := by
    change unary rs.length ++ rs.flatMap row = _
    rw [show rs = above ++ r :: below from rfl, List.flatMap_append, List.flatMap_cons]
    rfl
  have hb : cells r = cells left ++ (ratField x ++ cells right) := by
    simp [r,cells]
  have h₀ := outer_run rs.length (rows above ++ (row r ++ suffix))
    (unary above.length ++ y)
  obtain ⟨t,ht,hr⟩ := rows_run above (row r ++ suffix) y
  have h₁ := machine.run_append h₀ hr
  have h₂ := machine.run_append h₁ (enter_selected r suffix y)
  rw [hb,List.append_assoc (cells left),List.append_assoc (ratField x)] at h₂
  have h₃ := machine.run_append h₂
    (col_run left (ratField x ++ (cells right ++ suffix)) ys)
  have h₄ := machine.run_append h₃ (fetch x (cells right ++ suffix) ys)
  change ∃ t ≤ 6 * (encoded rs).length, machine.Halts t
    (clean outer (encoded rs ++ xs) (unary above.length ++ y))
    (clean (sub .fetch .done) (cells right ++ suffix) (ratField x ++ ys))
  rw [ha, List.append_assoc, List.append_assoc (rows above), List.append_assoc (row r)]
  refine ⟨_, ?_, h₄, rfl⟩
  rw [show row r = unary r.length ++ cells r from rfl, hb]
  simp only [List.length_append, length_unary]
  have hl : left.length < r.length := by simp [r]
  omega

end IntervalSums.Machine.Lookup
