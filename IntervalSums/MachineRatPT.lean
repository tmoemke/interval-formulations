/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachinePairPT
public import IntervalSums.MachineCanonical
public import IntervalSums.MachineCompare
public import Mathlib.Algebra.Field.Rat

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Uniform polynomial time for signed rational operations

The operands may be computed by arbitrary polynomial-time programs.
The arithmetic controls consume their two canonical fields without
a delimiter, and produce one reduced field or a single Boolean.
-/

namespace IntervalSums.Machine
open Fields SumProgram

variable {ι : Type} {R t : ι → Nat} {x y z : ι → Tape} {a b : ι → Rat}

/-- A stream subroutine consumes the first stream and writes the second.
Reverse its ports after transferring the input once. -/
theorem PT.stream (h : PT R x y) (p : Prog) (ht : Bound R t)
    (hp : ∀ i, Runs p (t i) (y i) [] [] (z i)) : PT R x z := by
  apply h.comp
  exact ⟨h.output,SumProgram.seq Pipe.shift (rev p),_,((h.output.scale 2).inc 2).add ht,
    fun i => (Pipe.send_run _).seq (hp i).rev⟩

theorem Bound.canonical (h : Bound R t) (op : Canonical.Kind) :
    Bound R (fun i => Canonical.stackTime op (t i)) := by
  have he : Bound R (fun i => Canonical.time op (t i)) := by
    simp only [Canonical.time_eq]
    cases op with
    | add => exact ((((h.pow 3).scale 2016).add ((h.pow 2).scale 5490)).add (h.scale 6970)).inc 3530
    | mul => exact ((((h.pow 3).scale 2016).add ((h.pow 2).scale 5364)).add (h.scale 6464)).inc 2742
  exact he.mono (by intro i; unfold Canonical.time; omega)

theorem PT.evalRat (h : PT R x (fun i => ratField (a i)))
    (g : PT R x (fun i => ratField (b i))) (op : Canonical.Kind) :
    PT R x (fun i => ratField (Canonical.eval op (a i) (b i))) := by
  have hh := h.append g
  apply hh.stream (Canonical.program op) (hh.output.canonical op)
  intro i
  have hr := Canonical.run op (a i) (b i) [] []
  rw [List.append_nil,List.append_nil] at hr
  exact hr

theorem PT.addRat (h : PT R x (fun i => ratField (a i)))
    (g : PT R x (fun i => ratField (b i))) :
    PT R x (fun i => ratField (a i + b i)) := h.evalRat g .add

theorem PT.mulRat (h : PT R x (fun i => ratField (a i)))
    (g : PT R x (fun i => ratField (b i))) :
    PT R x (fun i => ratField (a i * b i)) := h.evalRat g .mul


theorem PT.negRat (h : PT R x (fun i => ratField (a i))) :
    PT R x (fun i => ratField (-a i)) :=
  (h.mulRat (b := fun _ => -1) (PT.const h.input _)).eq (fun i => congrArg ratField (mul_neg_one (a i)))

theorem PT.subRat (h : PT R x (fun i => ratField (a i)))
    (g : PT R x (fun i => ratField (b i))) :
    PT R x (fun i => ratField (a i - b i)) :=
  (h.addRat g.negRat).eq (by intro i; rw [sub_eq_add_neg])

theorem Bound.compareRat (h : Bound R t) : Bound R (fun i => Compare.time (t i)) :=
  (((((h.mul (h.scale 3)).add (h.scale 9)).inc 14).scale 14 |>.add (h.scale 22)).inc 90
    |>.add (h.scale 168)).inc 664

/-- Drop the two header symbols of the natural field for zero or one. -/
theorem PT.toBit {b : ι → Bool} (h : PT R x (fun i => field (b i).toNat)) :
    PT R x (fun i => [b i]) := by
  apply h.comp
  refine ⟨h.output,SumProgram.seq (rev (single .pop)) (rev (single .pop)),_,
    Bound.const R 3, fun i => ?_⟩
  have he (v : Bool) : field v.toNat = [true,false,v] := by cases v <;> rfl
  rw [he]
  exact (SumProgram.drop true [] [false,b i]).rev.seq (SumProgram.drop false [] [b i]).rev

theorem PT.ltRat (h : PT R x (fun i => ratField (a i)))
    (g : PT R x (fun i => ratField (b i))) :
    PT R x (fun i => [decide (a i < b i)]) := by
  have hh := h.append g
  apply PT.toBit
  apply hh.stream ⟨Compare.State,Compare.machine,.start⟩ hh.output.compareRat
  intro i
  have hr := Compare.run (Product.sign (a i)) (Product.sign (b i))
    (a i).num.natAbs (a i).den (b i).num.natAbs (b i).den
    (a i).den_pos (b i).den_pos [] []
  rw [Compare.value_rat,Compare.value_rat,List.append_nil,List.append_nil] at hr
  obtain ⟨n,hn,hr⟩ := hr
  exact ⟨n,Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) hn,Compare.State.done,hr⟩


theorem PT.leRat (h : PT R x (fun i => ratField (a i)))
    (g : PT R x (fun i => ratField (b i))) :
    PT R x (fun i => [decide (a i ≤ b i)]) := by
  apply ((g.ltRat h).ite (PT.const h.input [false]) (PT.const h.input [true])).eq
  intro i
  by_cases hh : b i < a i
  · simp [hh,not_le.mpr hh]
  · simp [hh,le_of_not_gt hh]

theorem PT.eqRat (h : PT R x (fun i => ratField (a i)))
    (g : PT R x (fun i => ratField (b i))) :
    PT R x (fun i => [decide (a i = b i)]) := by
  apply ((h.leRat g).ite (g.leRat h) (PT.const h.input [false])).eq
  intro i
  rcases lt_trichotomy (a i) (b i) with h | h | h
  · simp [h.le,not_le.mpr h,h.ne]
  · simp [h]
  · simp [not_le.mpr h,h.ne']

theorem PT.maxRat (h : PT R x (fun i => ratField (a i)))
    (g : PT R x (fun i => ratField (b i))) :
    PT R x (fun i => ratField (max (a i) (b i))) := by
  apply ((h.leRat g).ite g h).eq
  intro i
  by_cases hh : a i ≤ b i
  · simp [hh]
  · simp [hh,max_eq_left (le_of_not_ge hh)]

theorem PT.minRat (h : PT R x (fun i => ratField (a i)))
    (g : PT R x (fun i => ratField (b i))) :
    PT R x (fun i => ratField (min (a i) (b i))) := by
  apply ((h.leRat g).ite h g).eq
  intro i
  by_cases hh : a i ≤ b i
  · simp [hh]
  · simp [hh,min_eq_right (le_of_not_ge hh)]

theorem PT.absRat (h : PT R x (fun i => ratField (a i))) :
    PT R x (fun i => ratField |a i|) := by
  apply (h.maxRat h.negRat).eq
  intro i
  rw [abs_eq_max_neg]

end IntervalSums.Machine
