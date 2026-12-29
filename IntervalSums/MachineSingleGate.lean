/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSinglePower
public import IntervalSums.GramRationalGrid

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The gate for a single proposed path and two masks -/
namespace IntervalSums.Machine.Single.Cells
open Anchor.Subdivision.Slice.Rational Words.Dimensions Words.Threshold

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {ι : Type} {R f a d j k : ι → ℕ} {x : ι → Tape}
    {p : ι → List Bool} {v g y : ι → ℚ} {c : ι → Cell} {s t : ι → Finset ℕ}

section
variable {u v : ι → Prop} [∀ i, Decidable (u i)] [∀ i, Decidable (v i)]

theorem iff_pt (hu : PT R x (fun i => [decide (u i)]))
    (hv : PT R x (fun i => [decide (v i)])) :
    PT R x (fun i => [decide (u i ↔ v i)]) :=
  (hu.ite hv hv.decNot).eq (by intro i; by_cases h : u i <;> simp [h])

theorem imp_pt (hu : PT R x (fun i => [decide (u i)]))
    (hv : PT R x (fun i => [decide (v i)])) :
    PT R x (fun i => [decide (u i → v i)]) :=
  (hu.ite hv (PT.const hu.input [true])).eq (by intro i; by_cases h : u i <;> simp [h])

end

theorem parent_pt (hp : PT R x (fun i => table (fun b => [b]) (p i))) :
    PT R x (fun i => table (fun b => [b]) (p i).dropLast) := by
  have n := tick_sub hp.size (b := fun _ => 1) (PT.const hp.input _)
  exact (hp.takeRows n (fun _ => Nat.sub_le _ _)).eq
    (by intro i; rw [List.dropLast_eq_take])

theorem valid_pt (hd : PT R x (fun i => field (d i)))
    (ha : PT R x (fun i => ticks (a i))) (hg : PT R x (fun i => ratField (g i)))
    (hs : PT R x (fun i => ticks (s i).card)) (ht : PT R x (fun i => ticks (t i).card))
    (hp : PT R x (fun i => table (fun b => [b]) (p i)))

    (h₁ : PT R x (fun i => code (follow (c i) (p i))))
    (h₂ : PT R x (fun i => code (follow (c i) (p i).dropLast))) :
    PT R x (fun i => [decide (validEnd (d i) (a i) (g i) (c i) (p i) (s i) (t i))]) := by
  have ne := (hp.size.countNat.decNatEq (PT.const hd.input (field 0))).decNot.eq
    (z := fun i => [decide (p i ≠ [])]) (by intro i; simp)
  have cond := (PT.const hd.input (field 1)).ltNat hp.size.countNat
  have h := need_pt hd ha (tick_sub hp.size (b := fun _ => 1) (PT.const hd.input _)) hg hs h₁
  have h' := need_pt hd ha
    (tick_sub (parent_pt hp).size (b := fun _ => 1) (PT.const hd.input _)) hg ht h₂
  exact ne.decAnd (h.decNot.decAnd (imp_pt cond h'))

theorem gate_pt (hd : PT R x (fun i => field (d i)))
    (ha : PT R x (fun i => ticks (a i))) (hf : PT R x (fun i => ticks (f i)))
    (hg : PT R x (fun i => ratField (g i))) (hc : PT R x (fun i => code (c i)))
    (hp : PT R x (fun i => table (fun b => [b]) (p i)))
    (hs : PT R x (fun i => ticks (s i).card)) (ht : PT R x (fun i => ticks (t i).card))
    (hy : PT R x (fun i => ratField (y i))) (hk : PT R x (fun i => ticks (k i)))
    (hj : PT R x (fun i => ticks (j i))) (hv : PT R x (fun i => ratField (v i)))

    (hks : PT R x (fun i => [decide (k i ∈ s i)]))
    (hjs : PT R x (fun i => [decide (j i ∈ s i)]))
    (hjt : PT R x (fun i => [decide (j i ∈ t i)]))
    (hb : Bound R (fun i => 2^(p i).length)) :
    PT R x (fun i => ratField
      (gate (d i) (a i) (f i) (g i) (c i) (p i) (s i) (t i) (y i) (k i) (j i) (v i))) := by
  have c₁ := follow_pt hc hp hb
  have c₂ := follow_pt hc (parent_pt hp) (hb.mono (by
    intro i
    exact Nat.pow_le_pow_right (by decide) (by rw [List.length_dropLast]; omega)))
  have mem := (iff_pt hjs (contains_pt c₁ hv)).decAnd (iff_pt hjt (contains_pt c₂ hv))
  have valid := valid_pt hd ha hg hs ht hp c₁ c₂
  have r := tick_sub (tick_add hf (b := fun _ => 1) (PT.const hd.input _)) hp.size
  have cmp := (refine_pt c₁ (levels_pt hd r hs) hv).leRat hy
  have check := mem.decAnd (imp_pt (hj.countNat.decNatEq hk.countNat)
    (valid.decAnd (hks.decAnd cmp)))
  exact check.decRat (PT.const hd.input (ratField 1)) (PT.const hd.input (ratField 0))

end IntervalSums.Machine.Single.Cells
