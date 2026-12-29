/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineScaleCoord
public import IntervalSums.RationalValue

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Local penalty and dyadic grid comparisons for scalar addresses
-/
namespace IntervalSums.Machine
open Enumerate

variable {ι : Type} {R n H e m lo hi v r : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {P : (i : ι) → Instance (n i) (A i) (S i) (I i) (Z i)}
    {L : (i : ι) → Levels (I i) (H i)} {w : (i : ι) → Z i → ℝ}
    {D : (i : ι) → PriceData (P i) (L i) (w i)}
    {zs : (i : ι) → Input (Z i)} {z : (i : ι) → Z i}
    [∀ i, Fintype (Z i)]

theorem PT.localFee {u : (i : ι) → Fin (2^Full.cap (m i))}
    (h : PT R x (fun i => ScalePT.prices (D i) (zs i)))
    (hH : PT R x (fun i => field (H i))) (hm : PT R x (fun i => ticks (m i)))
    (he : PT R x (fun i => field (e i))) (hl : PT R x (fun i => field (lo i)))
    (hr : PT R x (fun i => field (hi i))) (hu : PT R x (fun i => field (u i).val)) :
    PT R x (fun i => ratField ((D i).localFee (m i) (e i) (lo i) (hi i) (u i))) := by
  have two : PT R x (fun _ => ratField 2) := PT.const hm.input _
  have fee := PT.shiftFee (v := u) hH he hm.scalarCap hu (two.powRat hm)
  unfold ScalePT.prices at h
  let idx := fun j : StepIndex (fun i => (zs i).data) => j.1
  have t := h.localInput
  have a := t.left
  unfold ScalePT.row at a
  have mid := PT.scaleCut 1 a.right.right.right
  have test := (a.left.decNatEq (t.right.comp (he.pull idx))).decAnd
    (((t.right.comp (hl.pull idx)).decNatLe mid).decAnd
      (mid.decNatLe (t.right.comp (hr.pull idx))))
  have val := a.right.left.absRat.mulRat (t.right.comp (fee.pull idx))
  unfold PriceData.localFee
  exact PT.sumInput zs h _ (test.decRat val (b := fun _ => 0) (PT.const t.input _))

theorem PT.scaleTest (a : Fin 3)
    (h : PT R x (fun i => ScalePT.prices (D i) (zs i)))
    (hz : PT R x (fun i => ScalePT.row (D i) (z i)))
    (hn : PT R x (fun i => field (n i))) (he : PT R x (fun i => field (e i)))
    (hs : PT R x (fun i => field (r i))) (hl : PT R x (fun i => field (lo i)))
    (hr : PT R x (fun i => field (hi i))) (hv : PT R x (fun i => field (v i))) :
    PT R x (fun i => [(D i).test (e i) (r i) (lo i) (hi i) (z i) a (v i)]) := by
  unfold ScalePT.row at hz
  have l := h.scaleCoord hn he hl
  have u := h.scaleCoord hn he (hr.addNat (b := fun _ => 1) (PT.const hr.input _))
  have p := h.scaleCoord hn he (PT.scaleCut a hz.right.right.right)
  have two : PT R x (fun _ => ratField 2) := PT.const hn.input _
  have g := two.powRat (u.subRat l).ceilRat.tickClog
  have origin := (l.divRat g).floorRat.natRat.mulRat g
  exact (origin.addRat (hv.natRat.mulRat (g.divRat hs.natRat))).leRat p

end IntervalSums.Machine
