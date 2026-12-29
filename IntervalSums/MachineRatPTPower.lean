/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineRatPTSum
public import IntervalSums.MachineRatPTTicks

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Powers, scalar multiples and clipping

A power uses a unary counter. The widths of all reduced intermediate
powers grow at most linearly in the counter and the base width. The
running-time bound includes the repeated duplication of the base.
-/

namespace IntervalSums.Machine
open Dot

variable {ι : Type} {R n : ι → Nat} {x : ι → Tape} {a b : ι → Rat}

theorem width_pow (q : Rat) (k : Nat) :
    width (q^k) ≤ 1 + k*(ratField q).length := by
  induction k with
  | zero => rw [pow_zero,Nat.zero_mul]; exact Nat.le_refl _
  | succ k ih =>
    rw [pow_succ,Nat.succ_mul]
    have := width_mul (q^k) q
    have := encoded_lower q
    omega

theorem PT.powRat (h : PT R x (fun i => ratField (a i))) (g : PT R x (fun i => ticks (n i))) :
    PT R x (fun i => ratField ((a i)^(n i))) := by
  let s := fun i k => Frame.encode (ratField (a i)) (ratField ((a i)^k))
  have hs : Short (fun j : (i : ι) × Fin (n i) => R j.1)
      (fun j => ratField ((a j.1)^j.2.val)) := by
    refine (((((g.count_bound.mul h.output).inc 1).scale 4).inc 3).pull
      (fun j : (i : ι) × Fin (n i) => j.1)).mono (fun j => ?_)
    apply Nat.le_trans (encoded_upper _)
    have hw := width_pow (a j.1) j.2.val
    have := Nat.mul_le_mul_right (ratField (a j.1)).length j.2.isLt.le
    dsimp only
    omega
  have ha : Short (fun j : (i : ι) × Fin (n i) => R j.1) (fun j => ratField (a j.1)) := h.output.pull (fun j : (i : ι) × Fin (n i) => j.1)
  have z := PT.id (ha.pair hs)
  have init : PT R x (fun i => s i 0) :=
    (h.pair (PT.const h.input (ratField 1))).eq (by intro i; simp only [s,pow_zero])
  have r := g.iter s init ((z.left.pair (z.right.mulRat z.left)).eq
    (by intro j; simp only [s,pow_succ]))
  exact r.right

theorem PT.clampRat (h : PT R x (fun i => ratField (a i))) :
    PT R x (fun i => ratField (min 1 (max 0 (a i)))) := by
  have h0 : PT R x (fun _ => ratField 0) := PT.const h.input _
  have h1 : PT R x (fun _ => ratField 1) := PT.const h.input _
  exact h1.minRat (h0.maxRat h)

theorem PT.scaleRat (h : PT R x (fun i => field (n i)))
    (g : PT R x (fun i => ratField (b i))) :
    PT R x (fun i => ratField ((n i : Rat) * b i)) := h.natRat.mulRat g

end IntervalSums.Machine
