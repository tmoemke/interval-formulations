/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineScaleScore
public import IntervalSums.RationalPrice

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Summing the corrections for one address

Each slot uses the corresponding row of the report. The finite sum is
over a fixed slot set. The sum over meeting distances uses the input cap.
-/
namespace IntervalSums.Machine
open Enumerate Geometry

variable {ι : Type} {R n H e m k lo hi : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {P : (i : ι) → Instance (n i) (A i) (S i) (I i) (Z i)}
    {L : (i : ι) → Levels (I i) (H i)} {w : (i : ι) → Z i → ℝ}
    {D : (i : ι) → PriceData (P i) (L i) (w i)}
    {zs : (i : ι) → Input (Z i)} {z : (i : ι) → Z i}
    {code : (i : ι) → Z i → Tape} {f : ι → Prices.Report}

theorem PT.fixedSum {α : Type} (s : Finset α) (g : ι → α → ℚ)
    (hx : Short R x) (h : ∀ a, PT R x (fun i => ratField (g i a))) :
    PT R x (fun i => ratField (∑ a ∈ s, g i a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (PT.const hx (ratField 0)).eq (fun i => by rw [Finset.sum_empty])
  | @insert a s ha ih =>
    exact ((h a).addRat ih).eq (fun i => by rw [Finset.sum_insert ha])

variable [∀ i, Fintype (Z i)]

theorem PT.scaleBill (p : Fin 96) (he : ScalePT.Evaluates (fun i => (D i).score) code)
    (hc : PT R x (fun i => code i (z i)))
    (h : PT R x (fun i => ScalePT.prices (D i) (zs i)))
    (hz : PT R x (fun i => ScalePT.row (D i) (z i)))
    (hn : PT R x (fun i => field (n i))) (hm : PT R x (fun i => ticks (m i)))
    (hp : PT R x (fun i => field (e i))) (hk : PT R x (fun i => ticks (k i)))
    (hl : PT R x (fun i => field (lo i))) (hr : PT R x (fun i => field (hi i)))
    (hf : PT R x (fun i => ScalePT.slots (Full.resolution (m i) (k i)) (f i (k i)))) :
    PT R x (fun i => ratField ((D i).bill (m i) (e i) (lo i) (hi i) (f i) (z i) (k i) p)) := by
  have a := hz
  unfold ScalePT.row at a
  have tests := h.makeTests hz hn a.left (hm.scalarPrecision hk.countNat) hl hr (hf.slotMarks p)
  have val := PT.scaleLocalValue p he hc hz hk hl hr tests
  exact (hp.decNatEq (a.left.addNat hk.countNat)).decRat val
    (b := fun _ => 0) (PT.const h.input _)

theorem PT.scaleAddress (he : ScalePT.Evaluates (fun i => (D i).score) code)
    (hc : PT R x (fun i => code i (z i)))
    (h : PT R x (fun i => ScalePT.prices (D i) (zs i)))
    (hz : PT R x (fun i => ScalePT.row (D i) (z i)))
    (hn : PT R x (fun i => field (n i))) (hm : PT R x (fun i => ticks (m i)))
    (hp : PT R x (fun i => field (e i)))
    (hl : PT R x (fun i => field (lo i))) (hr : PT R x (fun i => field (hi i)))
    (hf : PT R x (fun i => ScalePT.report (m i) (f i))) :
    PT R x (fun i => ratField (∑ k ∈ Finset.range (Full.cap (m i)), ∑ p,
      (D i).bill (m i) (e i) (lo i) (hi i) (f i) (z i) k p)) := by
  unfold ScalePT.report at hf
  let l := fun i => List.range (Full.cap (m i))
  let idx := fun j : StepIndex l => j.1
  apply PT.sumRange hm.scalarCap
  have a := (Words.Lists.range_pt hm.scalarCap).localInput
  have slot := (a.right.comp (hf.pull idx)).nth (v := record l) a.left
    (fun j => List.getElem?_range (List.mem_range.mp (record_mem l j)))
  apply PT.fixedSum _ _ a.input
  intro p
  exact PT.scaleBill (f := fun j => f (idx j)) p (he.pull idx)
    (a.right.comp (hc.pull idx)) (a.right.comp (h.pull idx)) (a.right.comp (hz.pull idx))
    (a.right.comp (hn.pull idx)) (a.right.comp (hm.pull idx)) (a.right.comp (hp.pull idx))
    a.left (a.right.comp (hl.pull idx)) (a.right.comp (hr.pull idx)) slot

end IntervalSums.Machine
