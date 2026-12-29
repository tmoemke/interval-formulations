/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLPDown
public import IntervalSums.MachineLPCrossing

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Deciding whether a candidate upward crossing is active -/
namespace IntervalSums.Machine.Gate
open Single
open Flow.TreeGram.Automaton
open Signed.Gram

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {ι : Type} {R n H D k K m M : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {sk : (i : ι) → S i → Tape}
    {ak : (i : ι) → A i → Tape}
    {P : (i : ι) → Instance (n i) (A i) (S i) (I i) (Z i)}
    {X : (i : ι) → Fin (n i) → A i → ℕ} {δ : ι → ℝ}
local notation "Tuple" => fun i => Decor (P i) (X i) (δ i) (H i) (D i) (TurnRead.rules (k i))
local notation "label" => fun i (t : (Tuple) i) => LPPT.tuple (sk i) (ak i) t

open Upper Upper.NamedKey Upper.NamedKey.ExpandedPositions Words.Dimensions RankData
open TurnRead.Physical.Build.Closed

variable {b : ι → Fin 16} {d : (i : ι) → Fin (Full.cap (m i))} {C : ι → Cuts}
    {u : ι → ℕ} {a : (i : ι) → ShortHeader.Query (m i)}

variable {t : (i : ι) → Fin (1+(d i).val)}

theorem edge
    (hl : PT R x (fun i => ticks (C i).lo)) (hr : PT R x (fun i => ticks (C i).hi))
    (hs : PT R x (fun i => ticks (C i).split)) (hb : PT R x (fun i => Catalog.fin (b i)))
    (hd : PT R x (fun i => Catalog.fin (d i))) (ht : PT R x (fun i => Catalog.fin (t i))) :
    PT R x (fun i => ticks (Rising.edge (C i) (b i) (d i) (t i))) := by
  classical
  have cmp := hb.fixedMap Catalog.fin_inj (fun j => [decide (Cuts.onRight Cuts.colors j)])
  apply ((ht.countNat.decNatEq hd.countNat).ite hs (cmp.ite hl hr)).eq
  intro i
  simp only [Rising.edge,Rising.site,Cuts.ref,decide_eq_true_eq]
  split_ifs <;> rfl

theorem up
    (hn : PT R x (fun i => ticks (n i))) (hH : PT R x (fun i => ticks (H i)))
    (hm : PT R x (fun i => ticks (m i))) (hu : PT R x (fun i => ticks (u i)))
    (hl : PT R x (fun i => ticks (C i).lo)) (hr : PT R x (fun i => ticks (C i).hi))
    (hs : PT R x (fun i => ticks (C i).split)) (hb : PT R x (fun i => Catalog.fin (b i)))
    (hd : PT R x (fun i => Catalog.fin (d i))) (ht : PT R x (fun i => Catalog.fin (t i)))
    (ha : Checked R x a) :
    Ready R x (label) (fun i => Rising.read (C i) (u i) (b i) (d i) (t i)
      (a i).missing (a i).source (a i).target) := by
  have he := edge hl hr hs hb hd ht
  have hh := Words.Threshold.tick_sub hu ht
  have hL := minTicks (Words.Threshold.tick_sub he (b := fun _ => 1) (PT.const hn.input _)) hn
  have hR := minTicks he hn
  have addr := hb.fixedMap Catalog.fin_inj (fun j => [(Rising.side j).1])
  have hz : PT R x (fun i => ticks ((if (Rising.side (b i)).1 then
      Rising.right (n i) (Rising.edge (C i) (b i) (d i) (t i))
      else Rising.left (n i) (Rising.edge (C i) (b i) (d i) (t i))).val)) :=
    (addr.ite hR hL).eq (fun i => by split <;> rfl)
  have zero := PT.const hn.input (field 0)
  have cmp : PT R x (fun i => [decide (Rising.valid (C i) (b i) (d i) (t i) (n i) (H i) (u i))]) :=
    (hb.countNat.ltNat (b := fun _ => 4) (PT.const hn.input _)).decAnd
      ((zero.ltNat hd.countNat).decAnd ((ht.countNat.decNatLe hu.countNat).decAnd
        (((tick_add hh hd).countNat.decNatLe hH.nextTicks.countNat).decAnd
          ((zero.ltNat he.countNat).decAnd ((he.countNat.decNatLe hn.countNat).decAnd
            ((hl.countNat.decNatLe hz.countNat).decAnd (hz.countNat.ltNat hr.countNat)))))))
  have ht' := Words.Threshold.tick_sub
    (tick_mul (a := fun _ => 2) (PT.const hn.input _) (Catalog.cap_pt hm)) ht
  have tag := ha.atTag (tag := fun i => Rising.tag (b i) (d i) (t i))
    (hd.pair (ht'.pair (hb.fixedMap Catalog.fin_inj (fun j => Catalog.fin (Rising.orientation j)))))
  have side := hb.fixedMap Catalog.fin_inj (fun j => [(Rising.side j).2])
  apply Ready.choose cmp
  · exact crossing hL hR hh hd ha.miss (Range.choose side ha.target tag) (Range.choose side tag ha.target)
  exact Ready.fixed ha.miss.boolRat

end IntervalSums.Machine.Gate
