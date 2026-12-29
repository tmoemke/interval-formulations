/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineRatPTNat
public import Mathlib.Data.Rat.Floor

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Rounding signed rationals to natural fields

A negative input has both natural floor and natural ceiling zero.
For nonnegative inputs, division of the two unsigned fields gives
the floor, and one rational comparison decides the final rounding.
-/

namespace IntervalSums.Machine

theorem floor_unsigned {q : Rat} (h : 0 ≤ q) :
    ⌊q⌋₊ = q.num.natAbs / q.den := by
  have he : (q.num.natAbs:Rat) / q.den = q := by
    rw [← Int.cast_natCast,Int.natAbs_of_nonneg (Rat.num_nonneg.mpr h), Rat.num_div_den]
  apply eq_of_forall_le_iff
  intro k
  rw [Nat.le_floor_iff h,Nat.le_div_iff_mul_le q.den_pos]
  have hd : (0:Rat) < q.den := by exact_mod_cast q.den_pos
  conv_lhs => rhs; rw [← he]
  rw [le_div_iff₀ hd]
  exact_mod_cast Iff.rfl

theorem ceil_step (q : Rat) :
    ⌈q⌉₊ = if (⌊q⌋₊:Rat) < q then ⌊q⌋₊+1 else ⌊q⌋₊ := by
  split
  · next h =>
    refine Nat.le_antisymm (Nat.ceil_le.mpr ?_) (Nat.lt_ceil.mpr h)
    rw [Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one q).le
  · next h => exact Nat.le_antisymm (Nat.ceil_le.mpr (le_of_not_gt h)) (Nat.floor_le_ceil q)

variable {ι : Type} {R : ι → Nat} {x : ι → Tape} {q : ι → Rat}

theorem PT.floorRat (h : PT R x (fun i => ratField (q i))) :
    PT R x (fun i => field ⌊q i⌋₊) := by
  have hz : PT R x (fun _ => ratField 0) := PT.const h.input _
  apply ((h.ltRat hz).ite (PT.const h.input (field 0)) (h.numerator.divNat h.denominator)).eq
  intro i
  by_cases hh : q i < 0
  · simp [hh,Nat.floor_of_nonpos hh.le]
  · simp [hh,floor_unsigned (le_of_not_gt hh)]

theorem PT.ceilRat (h : PT R x (fun i => ratField (q i))) :
    PT R x (fun i => field ⌈q i⌉₊) := by
  have hf := h.floorRat
  have ho : PT R x (fun _ => field 1) := PT.const h.input _
  apply ((hf.natRat.ltRat h).ite (hf.addNat ho) hf).eq
  intro i
  rw [ceil_step]
  simp only [decide_eq_true_eq]
  split <;> rfl

end IntervalSums.Machine
