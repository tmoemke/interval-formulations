/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineYieldSites

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Compiling site indicators and the per-address shift fee -/
namespace IntervalSums.Machine.Yield
open Flow Flow.TreeGram Flow.TreeGram.Automaton ReaderData
open Signed.Gram TurnRead.Physical.Direct Single Words.Dimensions Words.Threshold

set_option synthInstance.maxSize 65536
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
noncomputable section

variable {ι : Type} {R n H D k m M h : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {sk : (i : ι) → S i → Tape}
    {ak : (i : ι) → A i → Tape}
    {P : (i : ι) → Instance (n i) (A i) (S i) (I i) (Z i)}
    {X : (i : ι) → Fin (n i) → A i → ℕ} {δ : ι → ℝ}
    {G : (i : ι) → Site (n i) (H i) (m i)}
    {t : (i : ι) → Fin (n i+1)}

local notation "Tuple" => fun i => Decor (P i) (X i) (δ i) (H i) (D i) (TurnRead.rules (k i))
local notation "label" => fun i (t : (Tuple) i) => LPPT.tuple (sk i) (ak i) t

theorem siteReader (hH : PT R x (fun i => ticks (H i))) (hm : PT R x (fun i => ticks (m i)))
    (hg : PT R x (fun i => site (G i))) :
    Prepared R x (label) (fun i => Incidence.reader (G i) id) := by
  have g := hg
  unfold site Single.span pairKey Catalog.fin at g
  have d := Catalog.cap_pt hm
  have l := g.right.right.right.left
  have r := g.right.right.right.right
  have hc := minimum (tick_add g.left g.right.right.left) (succ hH)
  unfold Incidence.reader
  refine Prepared.tensor (Prepared.blockAt l.left g.left d ?_)
    (Prepared.tensor (Prepared.blockAt r.left g.left d ?_)
      (Prepared.blockAt l.left hc d ?_))
  · intro κ ix y a b u hy ha hb hu
    have l' := hy.comp (l.pull ix)
    exact indicator_pt ((ha.countNat.decNatEq l'.left.countNat).decAnd
      ((hb.countNat.decNatEq l'.right.countNat).decAnd
        (source_pt (G := fun i => G (ix i)) (u := u) (hy.comp (hg.pull ix)) hu)))
  · intro κ ix y a b u hy ha hb hu
    have r' := hy.comp (r.pull ix)
    exact indicator_pt ((ha.countNat.decNatEq r'.left.countNat).decAnd
      ((hb.countNat.decNatEq r'.right.countNat).decAnd
        (target_pt (G := fun i => G (ix i)) (u := u) (hy.comp (hH.pull ix))
          (hy.comp (hm.pull ix)) (hy.comp (hg.pull ix)) hu)))
  · intro κ ix y a b u hy ha hb _
    have c := hy.comp (r.left.countNat.pull ix)
    exact indicator_pt ((ha.countNat.decNatLe c).decAnd (c.decNatLe hb.countNat))

theorem penaltyReader (hH : PT R x (fun i => ticks (H i))) (hm : PT R x (fun i => ticks (m i)))
    (ht : PT R x (fun i => ticks (t i).val)) (hh : PT R x (fun i => ticks (h i))) :
    Prepared R x (label) (fun i => penaltySlack id (t i) (h i) (Full.cap (m i)) (2^m i)) := by
  have cap := Catalog.cap_pt hm
  have a : PT R x (fun _ => ratField 18) := PT.const hm.input _
  have f := Cells.two_pt hm
  unfold penaltySlack
  apply Prepared.readAt ht hh cap
  intro κ ix y u hy hu
  have fee := PT.shiftFee (v := u) (hy.comp (hH.countNat.pull ix)) (hy.comp (hh.countNat.pull ix))
    (hy.comp (cap.pull ix)) hu (hy.comp (f.pull ix))
  exact (hy.comp ((a.divRat f).pull ix)).subRat (fee.divRat (hy.comp (a.pull ix)))

end
end IntervalSums.Machine.Yield
