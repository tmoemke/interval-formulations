/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineWordsPT
public import IntervalSums.MachineRatPTDigits
public import IntervalSums.MachineTabulatePT

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Computing the dimensions of the counter code

The numerical precision and number of queries arrive as binary fields.
The maximum level and rank cap are short loop counts. The candidate
length is computed from these data, including all products and the
binary lengths entering the threshold code.
-/
namespace IntervalSums.Machine.Words.Dimensions
open Fields SumProgram CutCode

variable {ι : Type} {R k m h K a b : ι → Nat} {x : ι → Tape}

theorem tick_add (ha : PT R x (fun i => ticks (a i))) (hb : PT R x (fun i => ticks (b i))) :
    PT R x (fun i => ticks (a i+b i)) :=
  (ha.append hb).eq (fun _ => by simp [ticks])

theorem tick_mul (ha : PT R x (fun i => ticks (a i))) (hb : PT R x (fun i => ticks (b i))) :
    PT R x (fun i => ticks (a i*b i)) := by
  apply (ha.repeatBits hb).eq
  intro i
  induction a i with
  | zero => rw [Nat.zero_mul]; rfl
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,ih,Nat.succ_mul,Nat.add_comm]
    simp [ticks]

theorem width_ticks (hk : PT R x (fun i => field (k i))) :
    PT R x (fun i => ticks (widthOf (k i))) := by
  have two : PT R x (fun _ => field 2) := PT.const hk.input _
  exact ((two.mulNat hk).addNat two).tickDigits

theorem log_ticks (ha : PT R x (fun i => field (a i))) :
    PT R x (fun i => ticks (a i).log2) := by
  apply ha.tickDigits.comp
  refine ⟨ha.tickDigits.output,rev (single .pop),_,Bound.const R 1,fun i => ?_⟩
  rw [digits,ticks,List.replicate_succ]
  exact (SumProgram.drop false [] _).rev

theorem generate (hk : PT R x (fun i => field (k i))) (hm : PT R x (fun i => field (m i)))
    (hh : PT R x (fun i => ticks (h i))) (hK : PT R x (fun i => ticks (K i)))
    (hp : Bound R (fun i => 2^(2*K i * CutCode.rankBits (k i) (m i) (h i)))) :
    PT R x (fun i => table (Rows.bits (widthOf (k i))) (candidates (k i) (m i) (h i) (K i))) := by
  have one : PT R x (fun _ => ticks 1) := PT.const hk.input _
  have two : PT R x (fun _ => field 2) := PT.const hk.input _
  have ranks := tick_mul (a := fun _ => 2) (PT.const hk.input _) hK
  have levels := tick_add hh one
  have symbols := width_ticks hk
  have s := tick_add (log_ticks (two.mulNat hm)) hh
  have p := tick_mul levels (tick_add symbols one)
  exact candidates_pt symbols.toUnary levels.toUnary ranks.toUnary
    (tick_mul ranks (tick_add s p)).toUnary hp

structure Input where
  precision : Nat
  queries : Nat
  level : Nat
  cap : Nat

namespace Input

def tape (i : Input) := Frame.encode (field i.precision) (Frame.encode (field i.queries)
  (Frame.encode (ticks i.level) (ticks i.cap)))

def result (i : Input) := table (Rows.bits (widthOf i.precision))
  (candidates i.precision i.queries i.level i.cap)

def budget (i : Input) := i.tape.length + 2^(2*i.cap * CutCode.rankBits i.precision i.queries i.level)

/-- Single input and single output. No schedule, dimension, or candidate
list is supplied to the controller. -/
theorem pt : PT budget tape result := by
  have ht : Short budget tape := (Bound.base budget).mono (fun i => Nat.le_add_right _ _)
  unfold tape at ht
  have z := PT.id ht
  exact generate z.left z.right.left z.right.right.left z.right.right.right
    ((Bound.base budget).mono (fun i => Nat.le_add_left _ _))

open Multitape

theorem tapes :
    ∃ (p : Prog) (d : Nat), ∀ i : Input,
      let tm := compile p.machine
      let src := setup (p.start, streams i.tape [])
      ∃ j ≤ (i.budget+2)^d, ∃ q, tm.Halts j src (setup (q,streams i.result [])) ∧
        ∀ a ≤ j, ∀ b, tm.run a src = some b →
          space b.2 ≤ i.tape.length + 4*(i.budget+2)^d + 4 := pt.tapes

end Input
end IntervalSums.Machine.Words.Dimensions
