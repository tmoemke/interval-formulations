/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineRatPT
public import Mathlib.Data.Rat.Lemmas

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reciprocal and division

For a nonzero reduced fraction one swap suffices to exchange numerator
and denominator. Branching on equality to zero implements Lean's total
reciprocal convention. The temporary swapped field is never interpreted
as a rational on this branch.
-/

namespace IntervalSums.Machine
open Fields SumProgram

namespace Reciprocal

def swapped (r : Rat) : Tape :=
  decide (r.num < 0) :: (field r.den ++ field r.num.natAbs)

def exchange : Prog := ⟨Swap.State,Swap.machine,.headA⟩
def restore (b : Bool) := SumProgram.seq exchange (rev (single (.push b)))
def program := branch (restore false) (restore true)

theorem run (r : Rat) :
    Runs program (4*(ratField r).length+7) (ratField r) [] (swapped r) [] := by
  let a := r.num.natAbs
  let b := r.den
  let s := decide (r.num < 0)
  have he : Runs exchange (2*(field a).length + 4*(field b).length + 4)
      (field a ++ field b) [] (field b ++ field a) [] := by
    have hr := Swap.run a b [] []
    rw [List.append_nil,List.append_nil] at hr
    exact ⟨_,Nat.le_refl _,.done,hr⟩
  have hr := he.seq (emit s [] (field b ++ field a)).rev
  have hb : (if s then restore true else restore false) = restore s := by cases s <;> rfl
  change Runs (restore s) _ _ _ _ _ at hr
  rw [← hb] at hr
  refine (choose s hr).mono ?_
  unfold ratField a b
  rw [List.length_cons,List.length_append]
  omega


theorem correct {r : Rat} (h : r ≠ 0) : swapped r = ratField r⁻¹ := by
  have hn : r.num ≠ 0 := fun h' => h (Rat.num_eq_zero.mp h')
  have hd : (0:Int) < r.den := Int.natCast_pos.mpr r.den_pos
  unfold swapped ratField
  rw [Rat.num_inv,Rat.den_inv_of_ne_zero h]
  rcases lt_or_gt_of_ne hn with hs | hs
  · simp [Int.sign_eq_neg_one_of_neg hs,hs,r.den_pos]
  · simp [Int.sign_eq_one_of_pos hs,not_lt.mpr hs.le,not_lt.mpr hd.le]

end Reciprocal

variable {ι : Type} {R n : ι → Nat} {x : ι → Tape} {a b : ι → Rat}

theorem PT.invRat (h : PT R x (fun i => ratField (a i))) :
    PT R x (fun i => ratField (a i)⁻¹) := by
  have sw : PT R x (fun i => Reciprocal.swapped (a i)) := by
    apply h.comp
    exact ⟨h.output,Reciprocal.program,_,(h.output.scale 4).inc 7,fun i => Reciprocal.run _⟩
  have hz : PT R x (fun _ => ratField 0) := PT.const h.input _
  apply ((h.eqRat hz).ite hz sw).eq
  intro i
  by_cases hh : a i = 0
  · simp [hh]
  · simp [hh,Reciprocal.correct hh]

theorem PT.divRat (h : PT R x (fun i => ratField (a i)))
    (g : PT R x (fun i => ratField (b i))) :
    PT R x (fun i => ratField (a i / b i)) :=
  (h.mulRat g.invRat).eq (fun i => by rw [div_eq_mul_inv])

theorem PT.natRat (h : PT R x (fun i => field (n i))) :
    PT R x (fun i => ratField (n i)) := by
  apply ((PT.const h.input [false]).append (h.append (PT.const h.input (field 1)))).eq
  intro i
  simp [ratField]

end IntervalSums.Machine
