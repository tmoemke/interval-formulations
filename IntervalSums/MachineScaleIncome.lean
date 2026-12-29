/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineScaleBill
public import IntervalSums.MachineScalePrices

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Income and local price of a scalar rule

The code table has the same address order as the prepared price rows.
Pairing the two tables by position avoids any injectivity condition
on codes, even when two addresses use the same score.
-/
namespace IntervalSums.Machine
open Enumerate

variable {ι : Type} {R n H e m lo hi : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {P : (i : ι) → Instance (n i) (A i) (S i) (I i) (Z i)}
    {L : (i : ι) → Levels (I i) (H i)} {w : (i : ι) → Z i → ℝ}
    {D : (i : ι) → PriceData (P i) (L i) (w i)}
    {zs : (i : ι) → Input (Z i)}
    {code : (i : ι) → Z i → Tape} {f : ι → Prices.Report}

theorem PT.zipTables {l : (i : ι) → List (Z i)} {a b : (i : ι) → Z i → Tape}
    (ha : PT R x (fun i => table (a i) (l i)))
    (hb : PT R x (fun i => table (b i) (l i))) :
    PT R x (fun i => table (fun z => Frame.encode (a i z) (b i z)) (l i)) := by
  let seq := fun i => List.range (l i).length
  let idx := fun j : StepIndex seq => j.1
  let pos := fun j : StepIndex seq => (⟨record seq j,List.mem_range.mp (record_mem seq j)⟩ :
    Fin (l j.1).length)
  have gen := Words.Lists.range_pt ha.size
  have v := gen.localInput
  have get := fun j : StepIndex seq => List.getElem?_eq_getElem (l := l j.1) (pos j).isLt
  have u := (v.right.comp (ha.pull idx)).nth v.left get
  have t := (v.right.comp (hb.pull idx)).nth v.left get
  let enc := fun i j => if hj : j < (l i).length then
      Frame.encode (a i (l i)[j]) (b i (l i)[j]) else []
  apply (gen.tabulate enc ((u.pair t).eq (fun j => by
    dsimp only [enc,idx]
    rw [dif_pos (List.mem_range.mp (record_mem seq j))]))).eq
  intro i
  rw [table,table,← List.map_coe_finRange_eq_range,List.map_map]
  congr 1
  conv_rhs => rhs; rw [← List.map_get_finRange (l i)]
  rw [List.map_map]
  apply List.map_congr_left
  intro j _
  simp [enc,j.isLt]

variable [∀ i, Fintype (Z i)]

theorem PT.scaleIncome (he : ScalePT.Evaluates (fun i => (D i).score) code)
    (hc : PT R x (fun i => table (code i) (zs i).data))
    (h : PT R x (fun i => ScalePT.prices (D i) (zs i)))
    (hn : PT R x (fun i => field (n i))) (hm : PT R x (fun i => ticks (m i)))
    (hp : PT R x (fun i => field (e i)))
    (hl : PT R x (fun i => field (lo i))) (hr : PT R x (fun i => field (hi i)))
    (hf : PT R x (fun i => ScalePT.report (m i) (f i))) :
    PT R x (fun i => ratField ((D i).income (m i) (e i) (lo i) (hi i) (f i))) := by
  have rows := h
  unfold ScalePT.prices at rows
  let idx := fun j : StepIndex (fun i => (zs i).data) => j.1
  have a := hc.zipTables rows
  have v := a.localInput
  have val := PT.scaleAddress (he.pull idx)
    v.left.left (v.right.comp (h.pull idx)) v.left.right
    (v.right.comp (hn.pull idx)) (v.right.comp (hm.pull idx)) (v.right.comp (hp.pull idx))
    (v.right.comp (hl.pull idx)) (v.right.comp (hr.pull idx)) (v.right.comp (hf.pull idx))
  have b := v.left.right
  unfold ScalePT.row at b
  unfold PriceData.income
  exact PT.sumInput zs a _ (b.right.left.mulRat val)

theorem PT.scalePrice {tag : (i : ι) → Protocol.Tag (n i) (m i)}
    (he : ScalePT.Evaluates (fun i => (D i).score) code)
    (hc : PT R x (fun i => table (code i) (zs i).data))
    (h : PT R x (fun i => ScalePT.prices (D i) (zs i)))
    (hn : PT R x (fun i => field (n i))) (hH : PT R x (fun i => field (H i)))
    (hm : PT R x (fun i => ticks (m i))) (hp : PT R x (fun i => field (e i)))
    (hl : PT R x (fun i => field (lo i))) (hr : PT R x (fun i => field (hi i)))
    (hf : PT R x (fun i => ScalePT.report (m i) (Protocol.report (tag i) (e i))))
    (hu : PT R x (fun i => field (tag i).2.2.val)) :
    PT R x (fun i => ratField ((D i).price (m i) (e i) (lo i) (hi i) (tag i))) := by
  have endpos := hr.subNat (b := fun _ => 1) (PT.const hr.input _)
  have income := PT.scaleIncome he hc h hn hm hp hl endpos hf
  have fee := h.localFee (u := fun i => Turns.memory _ (tag i).2.2.val) hH hm hp hl endpos
    (hu.modNat hm.scalarCap.powTwo)
  exact income.subRat fee

end IntervalSums.Machine
