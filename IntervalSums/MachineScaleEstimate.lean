/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineScaleReport

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reconstructing the rational estimates from a report

The scale certificate bounds the binary length of the dyadic block by
the ceiling logarithm of twice its scale. This follows for every price
table satisfying the mathematical specification, so no numerical height
bound is needed as an additional input.
-/
namespace IntervalSums.Machine
open Enumerate Geometry

variable {ι : Type} {R n H h k q : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {P : (i : ι) → Instance (n i) (A i) (S i) (I i) (Z i)}
    {L : (i : ι) → Levels (I i) (H i)} {w : (i : ι) → Z i → ℝ}
    {D : (i : ι) → PriceData (P i) (L i) (w i)}
    {z : (i : ι) → Z i} {t : ι → PriceData.Tests}

theorem PT.priceLevel (hz : PT R x (fun i => ScalePT.row (D i) (z i))) :
    PT R x (fun i => ticks ((D i).level (z i))) := by
  unfold ScalePT.row at hz
  have two : PT R x (fun _ => ratField 2) := PT.const hz.input _
  have g := (two.mulRat hz.right.right.left).ceilRat.tickClog
  apply hz.left.ticksNat
  apply g.count_bound.mono
  intro i
  apply Nat.le_of_not_gt
  intro hgt
  let s := 2 * (D i).scale (z i)
  have he : (2:ℝ) ^ (D i).level (z i) ≤ s := by
    rw [show (s : ℝ) = 2 * ((D i).scale (z i) : ℝ) from by simp [s],
      (D i).level_eq,(D i).scale_eq]
    exact (L i).lower _
  have h₀ : (2:ℚ) ^ (D i).level (z i) ≤ s := by exact_mod_cast he
  have h₁ : s ≤ (2:ℚ)^Nat.clog 2 ⌈s⌉₊ := by
    apply (Nat.le_ceil s).trans
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) ⌈s⌉₊
  exact (not_le_of_gt (pow_lt_pow_right₀ (by decide : (1:ℚ) < 2) hgt)) (h₀.trans h₁)

theorem PT.countMarks (a : Fin 3) (ht : PT R x (fun i => ScalePT.tests (q i) (t i))) :
    PT R x (fun i => ratField (∑ j ∈ Finset.range (q i - 1), if t i a (j+1) then 1 else 0)) := by
  have hq := Words.Threshold.tick_sub ht.testLength (b := fun _ => 1) (PT.const ht.input _)
  apply PT.sumRange hq
  let l := fun i => List.range (q i - 1)
  let idx := fun j : StepIndex l => j.1
  have u := (Words.Lists.range_pt hq).localInput
  have hj := Words.Dimensions.tick_add u.left (b := fun _ => 1) (PT.const u.input _)
  have present := PT.testAt a (u.right.comp (ht.pull idx)) hj (fun j => by
    have := List.mem_range.mp (record_mem l j)
    dsimp only [idx,l] at *
    omega)
  apply (present.ite (PT.const u.input (ratField 1)) (PT.const u.input (ratField 0))).eq
  intro j
  dsimp only [idx]
  split <;> rfl

theorem PT.scaleEstimate (p : Fin 96) (a : Fin 3)
    (ht : PT R x (fun i => ScalePT.tests (q i) (t i)))
    (hh : PT R x (fun i => ticks (h i))) (hk : PT R x (fun i => ticks (k i))) :
    PT R x (fun i => ratField (PriceData.estimate (h i) (k i) (q i) p (t i) a)) := by
  have two : PT R x (fun _ => ratField 2) := PT.const ht.input _
  have g := two.powRat hh
  have start := (PT.patternIndex p a hk).natRat.mulRat g
  exact start.addRat ((g.divRat ht.testLength.countNat.natRat).mulRat (ht.countMarks a))

theorem PT.scaleAnswer {s a b : ι → ℚ} (hs : PT R x (fun i => ratField (s i)))
    (ha : PT R x (fun i => ratField (a i))) (hb : PT R x (fun i => ratField (b i))) :
    PT R x (fun i => ratField (PriceData.answer (s i) (a i) (b i))) :=
  ((hb.subRat ha).divRat hs).clampRat

end IntervalSums.Machine
