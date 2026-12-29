/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineRatPTDigits

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Binary fields as loop counters

For a value bounded in the chosen resources one may materialize its
unary counter. Each iteration doubles the accumulator, appending one
tick if required. The bound is on the numeric value, not just on its
bit length. It is not needed for the logarithmic counters.
-/

namespace IntervalSums.Machine
open ReverseBits

theorem ticks_append (m n : Nat) : ticks m ++ ticks n = ticks (m+n) :=
  (List.replicate_add _ _ _).symm

namespace ReverseBits

def acc (x : Tape) (j : Nat) := value ((x.reverse.take j).reverse)

theorem tail_le (x y : Tape) : value y ≤ value (x ++ y) := by
  induction x with
  | nil => exact Nat.le_refl _
  | cons b x ih =>
    rw [List.cons_append,Binary.value_cons]
    omega

theorem acc_le (x : Tape) (j : Nat) : acc x j ≤ value x := by
  have he := tail_le (x.reverse.drop j).reverse (x.reverse.take j).reverse
  rw [← List.reverse_append,List.take_append_drop,List.reverse_reverse] at he
  exact he

theorem acc_next (x : Tape) {j : Nat} (hj : j < x.reverse.length) :
    acc x (j+1) = 2*acc x j + x.reverse[j].toNat := by
  rw [acc,List.take_succ_eq_append_getElem hj,List.reverse_append]
  exact Binary.value_cons _ _

theorem acc_end (x : Tape) : acc x x.reverse.length = value x := by
  rw [acc,List.take_length,List.reverse_reverse]

end ReverseBits

variable {ι : Type} {R n : ι → Nat} {x y : ι → Tape}

theorem PT.valueTicks (h : PT R x y) (hb : Bound R (fun i => value (y i))) :
    PT R x (fun i => ticks (value (y i))) := by
  let l := fun i => (y i).reverse
  let s := fun i k => ticks (acc (y i) k)
  have init : PT R x (fun i => s i 0) := PT.const h.input []
  have hs : Short (fun j : StepIndex l => R j.1) (fun j => s j.1 j.2.val) := by
    refine (hb.pull (fun j : StepIndex l => j.1)).mono (fun j => ?_)
    simp only [s,length_ticks]
    exact acc_le _ _
  have z := PT.id (h.reverseBits.localInput.left.output.pair hs)
  have twice := z.right.append z.right
  have bit := z.left.ite (PT.const z.input [false]) (PT.const z.input [])
  have r := h.reverseBits.fold s init ((twice.append bit).eq (fun j => by
    have he (v : Bool) : (if v then [false] else []) = ticks v.toNat := by cases v <;> rfl
    simp only [s,he,ticks_append,acc_next _ j.2.isLt,Nat.two_mul,record,l]))
  exact r.eq (fun i => by simp only [s,acc_end])

theorem PT.ticksNat (h : PT R x (fun i => field (n i))) (hb : Bound R n) :
    PT R x (fun i => ticks (n i)) := by
  have he (i) : value (word (digits (n i)) (n i)) = n i :=
    value_word Nat.lt_log2_self
  exact (h.wordNat.valueTicks (hb.mono (by intro i; rw [he]))).eq
    (by intro i; rw [he])

end IntervalSums.Machine
