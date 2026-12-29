/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineScaleFee
public import IntervalSums.MachineRatPTDyadic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Deciding the fixed pattern slots at a meeting

Only the height difference varies with the input. The slot is one of
96 fixed indices. The program can therefore specialize to its correction
type and to each of the three positions.
-/
namespace IntervalSums.Machine
open Geometry PatternIndex

variable {ι : Type} {R k a j b : ι → ℕ} {x : ι → Tape}

theorem PT.decNatIf {p : ι → Prop} [∀ i, Decidable (p i)]
    (hp : PT R x (fun i => [decide (p i)]))
    (ha : PT R x (fun i => field (a i))) (hb : PT R x (fun i => field (b i))) :
    PT R x (fun i => field (if p i then a i else b i)) := by
  apply (hp.ite ha hb).eq
  intro i
  by_cases h : p i <;> simp [h]

theorem PT.decImplies {p : Prop} {q : ι → Prop}
    [Decidable p] [∀ i, Decidable (q i)] (hq : PT R x (fun i => [decide (q i)])) :
    PT R x (fun i => [decide (p → q i)]) := by
  by_cases h : p
  · exact hq.eq (fun i => by simp [h])
  · exact (PT.const hq.input [true]).eq (fun i => by simp [h])

theorem PT.shiftJoined (hk : PT R x (fun i => ticks (k i)))
    (ha : PT R x (fun i => field (a i))) (hj : PT R x (fun i => field (j i)))
    (hb : PT R x (fun i => field (b i))) :
    PT R x (fun i => [decide (Shift.Joined (a i) (j i) (b i) (k i))]) := by
  have d := hk.powTwo
  exact ((ha.divNat d).decNatEq (hj.divNat d)).decAnd ((hj.divNat d).decNatEq (hb.divNat d))

theorem PT.patternValid (hk : PT R x (fun i => ticks (k i)))
    (ha : PT R x (fun i => field (a i))) (hj : PT R x (fun i => field (j i)))
    (hb : PT R x (fun i => field (b i))) [∀ i, Decidable (Valid (k i) (a i) (j i) (b i))] :
    PT R x (fun i => [decide (Valid (k i) (a i) (j i) (b i))]) := by
  have one : PT R x (fun _ => field 1) := PT.const hk.input _
  have prev := Words.Threshold.tick_sub hk (b := fun _ => 1) (PT.const hk.input _)
  have f := (hk.countNat.decNatEq (m := fun _ => 0) (PT.const hk.input _)).decOr
    (prev.shiftJoined ha hj hb).decNot
  have rest := (hk.shiftJoined ha hj hb).decAnd f
  have near := (hj.decNatLe (ha.addNat one)).decAnd ((hb.decNatLe (hj.addNat one)).decAnd rest)
  apply ((ha.decNatLe hj).decAnd ((hj.decNatLe hb).decAnd near)).eq
  intro i
  simp only [List.cons.injEq,and_true,decide_eq_decide]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩,
    fun h => ⟨h.left,h.right,h.nearLeft,h.nearRight,h.joined,h.first⟩⟩

theorem PT.patternCode (p : Part) (hk : PT R x (fun i => ticks (k i)))
    (ha : PT R x (fun i => field (a i))) (hj : PT R x (fun i => field (j i)))
    (hb : PT R x (fun i => field (b i))) :
    PT R x (fun i => field (code (k i) (a i) (j i) (b i) p).val) := by
  have one : PT R x (fun _ => field 1) := PT.const hk.input _
  have zero : PT R x (fun _ => field 0) := PT.const hk.input _
  have two : PT R x (fun _ => field 2) := PT.const hk.input _
  have four : PT R x (fun _ => field 4) := PT.const hk.input _
  have prev := Words.Threshold.tick_sub hk (b := fun _ => 1) (PT.const hk.input _)
  have mid := ((hj.divNat hk.powTwo).mulNat hk.powTwo).addNat prev.powTwo
  have s := (hj.ltNat mid).decNatIf zero one
  have l := two.mulNat (one.minNat (hj.subNat ha))
  have r := four.mulNat (one.minNat (hb.subNat hj))
  have part := (s.addNat l).addNat r
  cases p
  · exact part.addNat zero
  · exact part.addNat (b := fun _ => 8) (PT.const hk.input _)
  · exact part.addNat (b := fun _ => 16) (PT.const hk.input _)

theorem PT.patternIndex (p : Fin 96) (t : Fin 3) (hk : PT R x (fun i => ticks (k i))) :
    PT R x (fun i => field (pick (k i) 0 p t)) := by
  have prev := Words.Threshold.tick_sub hk (b := fun _ => 1) (PT.const hk.input _)
  have zero : PT R x (fun _ => field 0) := PT.const hk.input _
  have mid := (zero.mulNat hk.powTwo).addNat prev.powTwo
  have center := (mid.subNat (b := fun _ => 1) (PT.const hk.input _)).addNat
    (b := fun _ => p.val % 2) (PT.const hk.input _)
  have ht : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  rcases ht with rfl | rfl | rfl
  · exact center.subNat (b := fun _ => p.val / 2 % 2) (PT.const hk.input _)
  · exact center
  · exact center.addNat (b := fun _ => p.val / 4 % 2) (PT.const hk.input _)

end IntervalSums.Machine
