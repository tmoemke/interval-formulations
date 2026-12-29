/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineRatPTDiv
public import IntervalSums.MachineDiv

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Binary fields used in the rational computations

Both outputs of division are available, even when the divisor vanishes,
with the natural-number conventions of Lean. All the bounds refer to
encoded lengths. No unary conversion is needed for an arithmetic operand.
-/

namespace IntervalSums.Machine
open Fields SumProgram

variable {ι : Type} {R t a b : ι → Nat} {x y : ι → Tape}

theorem Bound.natArith (h : Bound R t) : Bound R (fun i => charge (t i)) :=
  (((((h.mul (h.scale 3)).add (h.scale 9)).inc 14).scale 7).add (h.scale 6)).inc 18

theorem PT.evalNat (h : PT R x (fun i => field (a i))) (g : PT R x (fun i => field (b i)))
    (op : Arithmetic.Kind) : PT R x (fun i => field (Arithmetic.eval op (a i) (b i))) := by
  have hh := h.append g
  apply hh.stream (arith op) (h.output.add g.output).natArith
  intro i
  have hr := pay op (a i) (b i) [] [] (Nat.le_refl _)
  unfold SumProgram.cons at hr
  rw [List.append_nil,List.append_nil] at hr
  exact hr

theorem PT.addNat (h : PT R x (fun i => field (a i))) (g : PT R x (fun i => field (b i))) :
    PT R x (fun i => field (a i + b i)) := h.evalNat g .add

theorem PT.subNat (h : PT R x (fun i => field (a i))) (g : PT R x (fun i => field (b i))) :
    PT R x (fun i => field (a i - b i)) := h.evalNat g (.sub false)

theorem PT.mulNat (h : PT R x (fun i => field (a i))) (g : PT R x (fun i => field (b i))) :
    PT R x (fun i => field (a i * b i)) := h.evalNat g .mul

theorem PT.ltNat (h : PT R x (fun i => field (a i))) (g : PT R x (fun i => field (b i))) :
    PT R x (fun i => [decide (a i < b i)]) :=
  PT.toBit (h.evalNat g (.sub true))

theorem PT.afterNat (h : PT R x (fun i => field (a i) ++ y i)) : PT R x y := by
  apply h.comp
  refine ⟨h.output,⟨Fields.Phase, fields Fields.skip, .header false⟩,_,
    h.output.inc 2,fun i => ?_⟩
  exact ⟨(field (a i)).length+2,by rw [List.length_append]; omega,
    Fields.Phase.done,Fields.skip_field _ _ _⟩

theorem PT.firstNat (h : PT R x (fun i => field (a i) ++ y i)) :
    PT R x (fun i => field (a i)) := by
  apply h.stream (SumProgram.seq SumProgram.push Pipe.wipe)
    (((h.output.scale 2).inc 3).add ((h.output.scale 2).inc 1))
  intro i
  have hr := move (a i) (y i) []
  unfold SumProgram.cons at hr
  rw [List.append_nil] at hr
  exact (hr.seq (Pipe.wipe_run _ _)).mono (by rw [List.length_append]; unfold size; omega)


theorem PT.divModNat (h : PT R x (fun i => field (a i))) (g : PT R x (fun i => field (b i))) :
    PT R x (fun i => field (a i / b i) ++ field (a i % b i)) := by
  have hh := h.append g
  have hw : Bound R (fun i => Division.time (field (a i) ++ field (b i)).length) :=
    ((hh.output.mul (hh.output.scale 3)).add (hh.output.scale 10)).inc 16
  apply hh.stream ⟨Division.State,Division.machine,.header true⟩ hw
  intro i
  obtain ⟨k,hk,h⟩ := Division.run_control (a i) (b i)
  exact ⟨k,by omega,Division.State.done,h⟩

theorem PT.divNat (h : PT R x (fun i => field (a i))) (g : PT R x (fun i => field (b i))) :
    PT R x (fun i => field (a i / b i)) := (h.divModNat g).firstNat

theorem PT.modNat (h : PT R x (fun i => field (a i))) (g : PT R x (fun i => field (b i))) :
    PT R x (fun i => field (a i % b i)) := (h.divModNat g).afterNat

variable {q : ι → Rat}

theorem PT.unsignedRat (h : PT R x (fun i => ratField (q i))) :
    PT R x (fun i => field (q i).num.natAbs ++ field (q i).den) := by
  apply h.comp
  exact ⟨h.output,rev (single .pop),_,Bound.const R 1,
    fun i => (SumProgram.drop _ [] _).rev⟩

theorem PT.numerator (h : PT R x (fun i => ratField (q i))) :
    PT R x (fun i => field (q i).num.natAbs) := h.unsignedRat.firstNat

theorem PT.denominator (h : PT R x (fun i => ratField (q i))) :
    PT R x (fun i => field (q i).den) := h.unsignedRat.afterNat

end IntervalSums.Machine
