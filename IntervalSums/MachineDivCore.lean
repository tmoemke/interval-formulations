/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineArithmetic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Restoring binary division on four tapes

At the start of a round the four stacks contain the remainder, divisor,
quotient and unread dividend. Only the last of these has its high bit
first. We double the remainder and append the next dividend bit, then
perform a trial subtraction. Each column stores its difference bit above
the quotient and the triple [true, divisor bit, minuend bit] above the
unread dividend. A false marker separates the triples from the dividend.

The last borrow decides whether to rewind the original bits or the
difference. Rewinding restores the divisor too, padded with high zeros.
One column takes six transitions, three in each direction. The quotient
bit for this round is the complement of the final borrow. For a zero
divisor the final phase discards the quotient, implementing Nat.div by
zero while leaving the dividend as the remainder.
-/
namespace IntervalSums.Machine.Division
open Fields Binary

inductive State where
  | header (first : Bool)
  | body (first : Bool)
  | load
  | readBit
  | mark
  | scan (borrow : Bool)
  | store (b borrow : Bool)
  | tag (borrow : Bool)
  | rewind (restore : Bool)
  | divisor (restore : Bool)
  | choose (restore : Bool)
  | clear (seen : Bool)
  | erase
  | flip (first : Bool)
  | trim (first : Bool)
  | emit (first : Bool)
  | prefixBits (first : Bool)
  | done
  deriving DecidableEq, Repr

open State

def machine : Control State where
  enumerate _ := [header false, header true, body false, body true, load, readBit, mark,
    scan false, scan true, store false false, store false true, store true false,
    store true true, tag false, tag true, rewind false, rewind true,
    divisor false, divisor true, choose false, choose true, clear false,
    clear true, erase, flip false, flip true, trim false, trim true, emit false,
    emit true, prefixBits false, prefixBits true, done]
  complete q := by
    cases q with
    | store b c => cases b <;> cases c <;> decide
    | header b | body b | scan b | tag b | rewind b | divisor b | choose b | clear b
    | flip b | trim b | emit b | prefixBits b => cases b <;> decide
    | _ => decide
  instruction q h :=
    match q with
    | .header first => h.src.map fun b =>
        (if b then header first else body first, ⟨.pop, save b true, .stay, .stay⟩)
    | .body first =>
      match h.width with
      | some _ => h.src.map fun b =>
          (body first, ⟨.pop, .pop, save (!first) b, save first b⟩)
      | none => some (if first then header false else load, Arithmetic.idle)
    | .load =>
      match h.buf with
      | some b => some (load, ⟨.stay, .push b, .pop, .stay⟩)
      | none => some (readBit, Arithmetic.idle)
    | .readBit =>
      match h.dst with
      | some d => some (mark, ⟨.push d, .stay, .stay, .pop⟩)
      | none => some (clear false, Arithmetic.idle)
    | .mark => some (scan false, ⟨.stay, .stay, .stay, .push false⟩)
    | .scan c =>
      match h.src, h.width with
      | none, none => some (rewind c, Arithmetic.idle)
      | x, y =>
        let a := x.getD false
        let b := y.getD false
        some (store b (borrow a b c), ⟨.pop, .pop, .push (bit a b c), .push a⟩)
    | .store b c => some (tag c, ⟨.stay, .stay, .stay, .push b⟩)
    | .tag c => some (scan c, ⟨.stay, .stay, .stay, .push true⟩)
    | .rewind r => h.dst.map fun b =>
        (if b then divisor r else readBit, ⟨.stay, .stay, save (!b) (!r), .pop⟩)
    | .divisor r => h.dst.map fun b => (choose r, ⟨.stay, .push b, .stay, .pop⟩)
    | .choose r => h.dst.map fun a =>
        (rewind r, ⟨.push (if r then a else h.buf.getD false), .stay, .pop, .pop⟩)
    | .clear seen =>
      match h.width with
      | some b => some (clear (seen || b), ⟨.stay, .pop, .stay, .stay⟩)
      | none => some (if seen then flip true else erase, Arithmetic.idle)
    | .erase =>
      match h.buf with
      | some _ => some (erase, ⟨.stay, .stay, .pop, .stay⟩)
      | none => some (flip true, Arithmetic.idle)
    | .flip first =>
      match (if first then h.src else h.buf) with
      | some b => some (flip first,
          ⟨if first then .pop else .stay, .push b, if first then .stay else .pop, .stay⟩)
      | none => some (trim first, Arithmetic.idle)
    | .trim first =>
      match h.width with
      | some false => some (trim first, ⟨.stay, .pop, .stay, .stay⟩)
      | some true => some (emit first, ⟨.push true, .pop, .stay, .push true⟩)
      | none => some (emit first, ⟨.push true, .stay, .stay, .push false⟩)
    | .emit first =>
      match h.width with
      | some b => some (emit first, ⟨.push true, .pop, .stay, .push b⟩)
      | none => some (prefixBits first, ⟨.stay, .stay, .stay, .push false⟩)
    | .prefixBits first =>
      match h.src with
      | some _ => some (prefixBits first, ⟨.pop, .stay, .stay, .push true⟩)
      | none => some (if first then flip false else done, Arithmetic.idle)
    | .done => none

def widen (x y : Tape) := x ++ List.replicate (y.length - x.length) false

theorem length_widen (x y : Tape) : (widen x y).length = max x.length y.length := by
  simp only [widen, List.length_append, List.length_replicate]
  omega

theorem value_widen (x y : Tape) : value (widen x y) = value x := by
  suffices ∀ k, value (x ++ List.replicate k false) = value x from this _
  intro k
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ', ← List.append_assoc, value_snoc, ih]; simp

def nextRem (x y : Tape) (c : Bool) :=
  if (diff x y c).2 then widen x y else (diff x y c).1

theorem length_nextRem (x y : Tape) (c : Bool) :
    (nextRem x y c).length = max x.length y.length := by
  unfold nextRem
  split <;> simp only [length_widen, length_diff]

theorem scan_run (x y : Tape) (c : Bool) (buf dst : Tape) :
    machine.run (6 * max x.length y.length + 1) (scan c, ⟨x, y, buf, dst⟩) =
      some (rewind (diff x y c).2, ⟨nextRem x y c, widen y x, buf, dst⟩) := by
  induction x, y, c using diff.induct generalizing buf dst with
  | case1 c => simp only [nextRem, diff]; cases c <;> rfl
  | case2 b bs c ih =>
    specialize ih (bit false b c :: buf) (true :: b :: false :: dst)
    have h := machine.run_append ih (y := _) (z :=
      (rewind (diff [] bs (borrow false b c)).2,
       ⟨(if (diff [] bs (borrow false b c)).2 then false else bit false b c) ::
          nextRem [] bs (borrow false b c), b :: widen bs [], buf, dst⟩)) (m := 3) rfl
    rw [show 6 * max ([] : Tape).length (b :: bs).length + 1 =
        6 * max ([] : Tape).length bs.length + 1 + 3 + 3 by simp; omega]
    simp only [nextRem, diff, prepend, widen, List.length_nil, List.length_cons,
      Nat.sub_zero, Nat.zero_sub, List.nil_append, List.cons_append, List.replicate_succ] at h ⊢
    split at h <;> simp_all only [↓reduceIte, Bool.false_eq_true] <;> exact h
  | case3 a as c ih =>
    specialize ih (bit a false c :: buf) (true :: false :: a :: dst)
    have h := machine.run_append ih (z :=
      (rewind (diff as [] (borrow a false c)).2,
       ⟨(if (diff as [] (borrow a false c)).2 then a else bit a false c) ::
          nextRem as [] (borrow a false c), false :: widen [] as, buf, dst⟩)) (m := 3) rfl
    rw [show 6 * max (a :: as).length ([] : Tape).length + 1 =
        6 * max as.length ([] : Tape).length + 1 + 3 + 3 by simp; omega]
    simp only [nextRem, diff, prepend, widen, List.length_nil, List.length_cons,
      Nat.sub_zero, Nat.zero_sub, List.nil_append, List.cons_append, List.replicate_succ] at h ⊢
    split at h <;> simp_all only [↓reduceIte, Bool.false_eq_true] <;> exact h
  | case4 a as b bs c ih =>
    specialize ih (bit a b c :: buf) (true :: b :: a :: dst)
    have h := machine.run_append ih (z :=
      (rewind (diff as bs (borrow a b c)).2,
       ⟨(if (diff as bs (borrow a b c)).2 then a else bit a b c) ::
          nextRem as bs (borrow a b c), b :: widen bs as, buf, dst⟩)) (m := 3) rfl
    rw [show 6 * max (a :: as).length (b :: bs).length + 1 =
        6 * max as.length bs.length + 1 + 3 + 3 by simp only [List.length_cons]; omega]
    simp only [nextRem, diff, prepend, widen, List.length_cons,
      Nat.succ_sub_succ_eq_sub, List.cons_append] at h ⊢
    split at h <;> simp_all only [↓reduceIte, Bool.false_eq_true] <;> exact h


def quotientBit (x y : Tape) := !(diff x y false).2

theorem next_balance (x y : Tape) :
    value (nextRem x y false) + value y * (quotientBit x y).toNat = value x := by
  have h := balance x y false
  unfold nextRem quotientBit
  cases hc : (diff x y false).2 <;> rw [hc] at h <;> simp [value_widen] at h ⊢
  exact h

theorem next_lt (x y : Tape) (d : Bool) (h : 0 < value y → value x < value y) :
    0 < value y → value (nextRem (d :: x) y false) < value y := by
  intro hy
  have hx := h hy
  have e := next_balance (d :: x) y
  have hb : value (d :: x) < 2 * value y := by
    rw [value_cons]
    cases d <;> simp <;> omega
  rw [quotientBit, borrow_lt] at e
  by_cases hlt : value (d :: x) < value y <;> simp [hlt] at e <;> omega

theorem round_run (x y q ds : Tape) (d : Bool) :
    machine.run (6 * max (x.length+1) y.length + 4)
      (readBit, ⟨x, y, q, d :: ds⟩) =
      some (readBit, ⟨nextRem (d :: x) y false, widen y (d :: x),
        quotientBit (d :: x) y :: q, ds⟩) := by
  have h := scan_run (d :: x) y false q (false :: ds)
  rw [List.length_cons] at h
  have g := machine.run_append (n := 2) (x := (readBit, ⟨x, y, q, d :: ds⟩)) rfl h
  rw [Nat.add_comm 2] at g
  exact machine.run_append g (m := 1) rfl

theorem round_balance (x y q : Tape) (d : Bool) :
    value (nextRem (d :: x) y false) + value y * value (quotientBit (d :: x) y :: q) =
      2 * (value x + value y * value q) + d.toNat := by
  have h := next_balance (d :: x) y
  rw [value_cons] at h
  rw [value_cons, Nat.mul_add (value y), Nat.mul_left_comm (value y) 2]
  omega

/-- Concatenating the already processed prefix and the unread suffix
conserves the dividend. The tape bounds include padded high zeros. -/
theorem process (x y q ds : Tape) (hx : 0 < value y → value x < value y) :
    ∃ (t : Nat) (r b z : Tape),
      machine.run t (readBit, ⟨x,y,q,ds⟩) = some (readBit, ⟨r,b,z,[]⟩) ∧
      t ≤ ds.length * (6 * (max x.length y.length + ds.length) + 4) ∧
      max r.length b.length ≤ max x.length y.length + ds.length ∧
      z.length = q.length + ds.length ∧ value b = value y ∧
      (0 < value b → value r < value b) ∧
      value r + value b * value z =
        2 ^ ds.length * (value x + value y * value q) + value ds.reverse := by
  induction ds generalizing x y q with
  | nil => exact ⟨0,x,y,q,rfl,by simp,by simp,rfl,rfl,hx,by simp [value_nil]⟩
  | cons d ds ih =>
    let u := nextRem (d :: x) y false
    let v := widen y (d :: x)
    let w := quotientBit (d :: x) y :: q
    have hv : value v = value y := value_widen _ _
    have hl : max u.length v.length ≤ max x.length y.length + 1 := by
      unfold u v
      rw [length_nextRem, length_widen, List.length_cons]
      omega
    obtain ⟨t,r,b,z,hr,ht,hb,hz,he,hlt,heq⟩ := ih u v w (by
      rw [hv]
      exact next_lt x y d hx)
    refine ⟨_,r,b,z,machine.run_append (round_run x y q ds d) hr,?_,?_,?_,he.trans hv,hlt,?_⟩
    · rw [List.length_cons,Nat.succ_mul ds.length,Nat.add_comm (ds.length * _)]
      exact Nat.add_le_add (by omega) (Nat.le_trans ht (Nat.mul_le_mul_left _ (by omega)))
    · rw [List.length_cons]
      omega
    · rw [hz,show w.length = q.length + 1 from rfl, List.length_cons]
      omega
    · rw [heq,hv,show value u + value y * value w =
          2 * (value x + value y * value q) + d.toNat from round_balance x y q d,
        List.reverse_cons,value_snoc,List.length_reverse,List.length_cons,Nat.pow_succ,
        Nat.mul_add (2 ^ ds.length) (2 * _),Nat.mul_assoc]
      ac_rfl

theorem clear_run (seen : Bool) (r b z : Tape) :
    machine.run (b.length + 1) (clear seen, ⟨r,b,z,[]⟩) =
      some (if seen || decide (0 < value b) then flip true else erase, ⟨r,[],z,[]⟩) := by
  induction b generalizing seen with
  | nil => cases seen <;> rfl
  | cons d b ih =>
    rw [List.length_cons,Control.run]
    have e : (seen || decide (0 < value (d :: b))) =
        (seen || d || decide (0 < value b)) := by
      cases d <;> simp [value_cons]
    rw [e]
    exact ih _

theorem erase_run (r z : Tape) :
    machine.run (z.length + 1) (erase, ⟨r,[],z,[]⟩) =
      some (flip true, ⟨r,[],[],[]⟩) := by
  induction z with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- Starting with the dividend reversed, produce two raw little-endian
words. The first is the remainder, the third the quotient. -/
theorem divide_raw (a b : Tape) :
    ∃ (t : Nat) (r z : Tape),
      machine.run t (readBit, ⟨[], b, [], a.reverse⟩) = some (flip true, ⟨r, [], z, []⟩) ∧
      t ≤ a.length * (6 * (b.length + a.length) + 4) + b.length + 2 * a.length + 3 ∧
      r.length ≤ b.length + a.length ∧ z.length ≤ a.length ∧
      value r = value a % value b ∧ value z = value a / value b := by
  obtain ⟨t,r,v,z,hr,ht,hl,hz,he,hlt,heq⟩ := process [] b [] a.reverse (by
    simp [value_nil])
  simp only [List.length_reverse,List.length_nil,Nat.zero_max,Nat.zero_add,
    List.reverse_reverse,value_nil,Nat.mul_zero,Nat.add_zero,he] at ht hl hz heq hlt
  have c := clear_run false r v z
  rw [he] at c
  have s := machine.run_append hr (m := v.length + 1 + 1)
    (z := (if false || decide (0 < value b) then flip true else erase, ⟨r,[],z,[]⟩)) c
  by_cases hb : 0 < value b
  · have H := (Nat.div_mod_unique hb).mpr ⟨heq,hlt hb⟩
    simp only [hb,decide_true,Bool.false_or,↓reduceIte] at s
    exact ⟨_,r,z,s,by omega,by omega,by omega,H.2.symm,H.1.symm⟩
  · have h0 : value b = 0 := by omega
    simp only [h0,Nat.lt_irrefl,decide_false,Bool.false_or,Bool.false_eq_true,↓reduceIte] at s
    simp only [h0,Nat.zero_mul,Nat.add_zero] at heq
    exact ⟨_,r,[],machine.run_append s (erase_run r z),by omega,by omega,Nat.zero_le _,
      by simp [h0,heq],by simp [h0,value_nil]⟩

end IntervalSums.Machine.Division
