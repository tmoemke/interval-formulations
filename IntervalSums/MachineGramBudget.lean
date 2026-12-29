/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachinePoly
public import IntervalSums.MachinePrinted
public import IntervalSums.GramTurnInput

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Scalar LP time resource

The machine works with the integer depth and moment. The resource
itself is only an accounting device. Its logarithm includes exactly
one factor for precision and one for the logarithm of the moment.
Capping this moment in the final estimate costs a fixed polynomial
in the input length.
-/

namespace IntervalSums.Machine.GramLP
open Signed.Gram Signed.Gram.Parameters Upper.NamedKey.GridFit

def expansion (n : ℕ) (p : Power) (ε : ℚ) :=
  (order p n (1/ε) + 2) ^ (2^depth 17 (1/ε))

def budget (x : Tape) (n : ℕ) (p : Power) (ε : ℚ) :=
  (x.length+2) * expansion n p ε

variable {ι : Type} (x : ι → Tape) (n : ι → ℕ) (p : ι → Power) (ε : ι → ℚ)

local notation "R" => (fun i => budget (x i) (n i) (p i) (ε i))

theorem bShort : Short R x :=
  (Bound.base R).mono fun _ => (Nat.le_add_right _ _).trans
    (Nat.le_mul_of_pos_right _ (by unfold expansion; positivity))

theorem bExpansion : Bound R (fun i => expansion (n i) (p i) (ε i)) :=
  (Bound.base R).mono fun _ => Nat.le_mul_of_pos_left _ (by positivity)

theorem bExp : Bound R (fun i => 2^(2^depth 17 (1/ε i))) :=
  (bExpansion x n p ε).mono fun _ => Nat.pow_le_pow_left (Nat.le_add_left _ _) _

theorem bDepth : Bound R (fun i => 2^depth 17 (1/ε i)) :=
  (bExp x n p ε).mono fun _ => Nat.lt_two_pow_self.le

theorem bOrder : Bound R (fun i => order (p i) (n i) (1/ε i)) :=
  (bExpansion x n p ε).mono fun i => (Nat.le_add_right _ _).trans
    (Nat.le_self_pow (by positivity) _)

theorem bMemory : Bound R (fun i => 2^Size.memory (depth 17 (1/ε i))) := by
  let h := bDepth x n p ε
  apply (h.mul ((h.scale 2).pow 2)).mono
  intro i
  rw [Size.memory,Full.cap,pow_add,mul_comm 2 (_+1),pow_mul,pow_succ' (2:ℕ) (depth 17 (1/ε i))]

theorem digits_le {e : ℚ} (he : 0 < e) : Input.digits e ≤ depth 17 (1/e) := by
  unfold Input.digits Enumerate.bits depth Enumerate.dyadic
  rw [show 2*e/2 = e by ring]
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  rw [Nat.ceil_le,pow_add,Nat.cast_mul]
  have hu : 1/e ≤ ((2^Nat.clog 2 ⌈1/e⌉₊:ℕ):ℚ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_pow_clog (by decide : 1 < 2) _))
  rw [show 16/e = 16*(1/e) by ring]
  exact mul_le_mul (by norm_num) hu (by positivity) (by positivity)

theorem bDigits (he : ∀ i, 0 < ε i) : Bound R (fun i => 2^Input.digits (ε i)) :=
  (bDepth x n p ε).mono (fun i => Nat.pow_le_pow_right (by decide) (digits_le (he i)))

end IntervalSums.Machine.GramLP
