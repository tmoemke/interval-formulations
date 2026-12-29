/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Comparison

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Request indices and joint codes

All prefix lengths and the final bit address are bounded even for
arbitrary answers. A fixed sequence of walk codes covers all subsets
of all the walks' probes. Positions of walk separators can be recorded
by an additional unary coding, or the walk counts can be fixed first.
-/

namespace IntervalSums.Comparison
open Finset

variable {h T U : ℕ}

theorem Cell.child_stop (c : Cell) (b : Bool) : (c.child b).stop ≤ c.stop := by
  by_cases hc : c.level = 0
  · simp [child,hc]
  have hw : 2^c.level = 2^(c.level-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  cases b <;> simp [child,hc,stop,mid] <;> omega

theorem Valid.stop {s : State} (hs : Valid h s) : (current h s).stop ≤ 2^h := by
  induction hs with
  | root => simp [current,Cell.stop]
  | next _ b ih => exact (Cell.child_stop _ b).trans ih

theorem trace_bound (f : Plan T) {s : State} (hs : Valid h s) (i : Fin T) :
    (trace h f s i).stop ≤ 2^h := by
  induction T generalizing s with
  | zero => exact Fin.elim0 i
  | succ T ih =>
    cases i using Fin.cases with
    | zero => simpa [trace] using hs.stop
    | succ i =>
      rw [trace,Fin.cons_succ]
      exact ih _ (hs.step _) _

theorem lengthAt_bound (c : Cell) (j : TestNo) : lengthAt c j ≤ c.stop := by
  have hw := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le c.level 1)
  have hc : j = 0 ∨ j = 1 ∨ j = 2 := (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) j
  rcases hc with rfl|rfl|rfl <;> simp [lengthAt,Cell.stop,Cell.mid,hw]

def index : Probe T → ℕ
  | .inl (_,_,e) => e
  | .inr e => e

theorem index_bound (f : Plan T) (u : Slot T) : index (addresses h f u) ≤ 2^h := by
  rcases u with ⟨i,j⟩|u
  · exact (lengthAt_bound _ _).trans (trace_bound f .root i)
  have he := (walk_valid f (.root (h := h))).stop
  exact (Nat.le_add_right _ _).trans he

theorem height_bound (hU : 1 < U) : 2^Nat.clog 2 U ≤ 2*U := by
  have hh : 0 < Nat.clog 2 U := by
    have hu := Nat.le_pow_clog (by decide : 1 < 2) U
    by_contra! h
    rw [show Nat.clog 2 U = 0 by omega,pow_zero] at hu
    omega
  have hp := Nat.pow_pred_clog_lt_self 2 hU
  rw [← Nat.succ_pred_eq_of_pos hh,pow_succ']
  exact Nat.mul_le_mul_left 2 hp.le

/-- The family can be enumerated over codes directly. The number of
codes counts candidates before any duplicates are removed. -/
theorem enumeration (hU : 1 < U) :
    Fintype.card (Code (steps U)) ≤ 2^11 * (2*U)^4608 ∧
    ∀ (w : Code (steps U)) (u : Slot (steps U)) (q : Probe (steps U)) (a : Reply),
      decode (Nat.clog 2 U) w u = some (q,a) → index q ≤ 2*U := by
  constructor
  · apply (code_card _).trans
    rw [show 36*steps U+11 = 11 + Nat.clog 2 U * 4608 by unfold steps; omega,pow_add,pow_mul]
    have := height_bound hU
    gcongr
  intro w u q a he
  unfold decode at he
  cases h : w.2 u with
  | none => simp [h] at he
  | some b =>
    simp [h] at he
    rw [← he.1]
    exact (index_bound _ _).trans (height_bound hU)

theorem multiple_codes (T r : ℕ) :
    Fintype.card (Fin r → Code T) ≤ 2^((36*T+11)*r) := by
  rw [Fintype.card_fun,Fintype.card_fin,pow_mul]
  exact Nat.pow_le_pow_left (code_card _) _

end IntervalSums.Comparison
