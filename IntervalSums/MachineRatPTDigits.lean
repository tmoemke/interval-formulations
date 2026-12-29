/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineRatPTRound
public import IntervalSums.MachineTabulatePT
public import Mathlib.Data.Nat.Log

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Widths, rounded binary logarithms and dyadic powers

A raw little-endian word is transformed into one framed bit per row
in most-significant-first order. Reading its length and subtracting one
computes the floor binary logarithm, with value zero at zero. A ceiling
logarithm uses the width of the predecessor above one.
-/

namespace IntervalSums.Machine
open Fields SumProgram

namespace ReverseBits

inductive State where
  | start | bit | mark
  deriving DecidableEq

open State

def machine : Control State where
  enumerate _ := [start,bit,mark]
  complete s := by cases s <;> decide
  instruction s h := match s with
    | .start => h.src.map fun _ => (bit, ⟨.stay,.stay,.stay,.push false⟩)
    | .bit => h.src.map fun b => (mark, ⟨.pop,.stay,.stay,.push b⟩)
    | .mark => some (start, ⟨.stay,.stay,.stay,.push true⟩)

def program : Prog := ⟨State,machine,.start⟩
def enc (b : Bool) : Tape := [b]

theorem scan (x y : Tape) :
    machine.run (3*x.length) (start,streams x y) =
      some (start,streams [] (table enc x.reverse ++ y)) := by
  induction x generalizing y with
  | nil => rfl
  | cons b x ih =>
    rw [List.reverse_cons,table_append,List.append_assoc,List.length_cons,Nat.mul_succ]
    exact ih (true :: b :: false :: y)

theorem run (x : Tape) :
    Runs program (3*x.length) x [] [] (table enc x.reverse) := by
  have h := scan x []
  rw [List.append_nil] at h
  exact ⟨_,Nat.le_refl _,start,h,rfl⟩

end ReverseBits

variable {ι : Type} {R n : ι → Nat} {x y : ι → Tape}

theorem PT.reverseBits (h : PT R x y) :
    PT R x (fun i => table ReverseBits.enc (y i).reverse) :=
  h.stream ReverseBits.program (h.output.scale 3) (fun _ => ReverseBits.run _)

theorem PT.bitLength (h : PT R x y) : PT R x (fun i => ticks (y i).length) :=
  h.reverseBits.size.eq (by intro i; rw [List.length_reverse])

theorem PT.wordNat (h : PT R x (fun i => field (n i))) :
    PT R x (fun i => word (digits (n i)) (n i)) := by
  apply h.stream ⟨Fields.Phase, fields Fields.unpack, .header false⟩
    ((h.output.scale 3).inc 3)
  intro i
  have hu := Fields.unpack_field (n i) [] []
  rw [List.append_nil,List.append_nil] at hu
  exact ⟨_,by rw [length_field]; omega,Fields.Phase.done,hu⟩

theorem PT.tickDigits (h : PT R x (fun i => field (n i))) :
    PT R x (fun i => ticks (digits (n i))) :=
  h.wordNat.bitLength.eq (by intro i; rw [length_word])

theorem PT.countNat (h : PT R x (fun i => ticks (n i))) :
    PT R x (fun i => field (n i)) := by
  have hs : Short (fun j : (i : ι) × Fin (n i) => R j.1) (fun j => field j.2.val) := by
    refine ((((h.count_bound.inc 1).scale 2).inc 1).pull
      (fun j : (i : ι) × Fin (n i) => j.1)).mono (fun j => ?_)
    rw [length_field]
    have hu := digits_le (show 0 < n j.1+1 by omega)
      (j.2.isLt.le.trans_lt (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide)
        (Nat.le_succ (n j.1)))))
    omega
  exact h.iter (fun _ k => field k) (PT.const h.input (field 0))
    ((PT.id hs).addNat (b := fun _ => 1) (PT.const hs _))


theorem PT.logNat (h : PT R x (fun i => field (n i))) :
    PT R x (fun i => field (n i).log2) :=
  h.tickDigits.countNat.subNat (b := fun _ => 1) (PT.const h.input _)

theorem clog_eq_digits {n : Nat} (hn : 1 < n) :
    Nat.clog 2 n = digits (n-1) := by
  apply eq_of_forall_ge_iff
  intro k
  rw [Nat.clog_le_iff_le_pow (by decide),digits,Nat.succ_le_iff,Nat.log2_lt (by omega)]
  omega

theorem PT.tickClog (h : PT R x (fun i => field (n i))) :
    PT R x (fun i => ticks (Nat.clog 2 (n i))) := by
  have one : PT R x (fun _ => field 1) := PT.const h.input _
  apply ((one.ltNat h).ite (h.subNat one).tickDigits (PT.const h.input [])).eq
  intro i
  by_cases hn : 1 < n i
  · simp [hn,clog_eq_digits hn]
  · simp [hn,Nat.clog_of_right_le_one (le_of_not_gt hn),ticks]

theorem PT.clogNat (h : PT R x (fun i => field (n i))) :
    PT R x (fun i => field (Nat.clog 2 (n i))) := h.tickClog.countNat

theorem PT.powTwo (h : PT R x (fun i => ticks (n i))) :
    PT R x (fun i => field (2^(n i))) := by
  have hs : Short (fun j : (i : ι) × Fin (n i) => R j.1)
      (fun j => field (2^j.2.val)) := by
    refine (((h.count_bound.scale 2).inc 1).pull
      (fun j : (i : ι) × Fin (n i) => j.1)).mono (fun j => ?_)
    rw [length_field]
    have hu := digits_le (Nat.zero_lt_of_lt j.2.isLt)
      (Nat.pow_lt_pow_right (by decide : 1 < 2) j.2.isLt)
    omega
  apply h.iter (fun _ k => field (2^k)) (PT.const h.input (field 1))
  exact ((PT.id hs).mulNat (b := fun _ => 2) (PT.const hs _)).eq
    (by intro j; rw [Nat.pow_succ])

end IntervalSums.Machine
