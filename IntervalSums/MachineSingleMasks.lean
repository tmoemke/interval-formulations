/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineSingleDistance

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The span, turn and bucket tests of one reported tag -/
namespace IntervalSums.Machine.Single
open Enumerate (Input)
open Flow Flow.TreeGram Flow.TreeGram.Automaton ReaderData
open Signed.Gram

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {ι : Type} {R n H D k K : ι → ℕ} {x : ι → Tape}
    {S A I Z C : ι → Type} {sk : (i : ι) → S i → Tape}
    {ak : (i : ι) → A i → Tape}
    {P : (i : ι) → Instance (n i) (A i) (S i) (I i) (Z i)}
    {X : (i : ι) → Fin (n i) → A i → ℕ} {δ : ι → ℝ}
local notation "Tuple" => fun i => Decor (P i) (X i) (δ i) (H i) (D i) (TurnRead.rules (k i))
local notation "label" => fun i (t : (Tuple) i) => LPPT.tuple (sk i) (ak i) t

open Words.Dimensions Words.Threshold Upper.NamedKey.GridFit
open TurnRead.Physical.Direct

variable {m M h l f z : ι → ℕ} {t u : (i : ι) → Fin (n i+1)}
    {s v : (i : ι) → Span (n i)} {d : (i : ι) → Fin (Full.cap (m i))}
    {T : ι → ℕ → ℚ} {q : (i : ι) → Fin (2^Full.cap (m i))}

theorem indicator_pt {p : ι → Prop} [∀ i, Decidable (p i)]
    (hp : PT R x (fun i => [decide (p i)])) :
    PT R x (fun i => ratField (if p i then 1 else 0)) :=
  hp.decRat (PT.const hp.input (ratField 1)) (PT.const hp.input (ratField 0))

theorem Ready.spanTest (ht : PT R x (fun i => ticks (t i).val))
    (hh : PT R x (fun i => ticks (h i))) (hs : PT R x (fun i => span (s i))) :
    Ready R x (label) (fun i => Literal.spanTest (t i) (h i) (s i)) := by
  unfold span pairKey Catalog.fin at hs
  unfold Ready Literal.spanTest test
  apply Prepared.blockAt ht hh (K := fun _ => 0) (PT.const ht.input _)
  intro κ ix y l r u hy hl hr _
  have s' := hy.comp (hs.pull ix)
  exact indicator_pt ((hl.countNat.decNatEq s'.left.countNat).decAnd
    (hr.countNat.decNatEq s'.right.countNat))

theorem Ready.turnTest {a : (i : ι) → Fin (2^l i)}
    (ht : PT R x (fun i => ticks (t i).val))
    (hh : PT R x (fun i => ticks (h i))) (hl : PT R x (fun i => ticks (l i)))
    (ha : PT R x (fun i => ticks (a i).val)) :
    Ready R x (label) (fun i => Literal.turnTest (t i) (h i) (a i)) := by
  unfold Ready Literal.turnTest test
  apply Prepared.readAt ht hh hl
  intro κ ix y j hy hj
  exact (indicator_pt (hj.decNatEq (hy.comp (ha.countNat.pull ix)))).eq
    (by intro i; simp [Fin.ext_iff])

theorem Ready.bucketTest (ht : PT R x (fun i => ticks (t i).val))
    (hh : PT R x (fun i => ticks (h i))) (hl : PT R x (fun i => ticks (l i)))
    (hz : PT R x (fun i => ticks (z i))) :
    Ready R x (label) (fun i => Literal.bucketTest (t i) (h i) (l i) (z i)) := by
  have e := minimum hh hl
  have b := hl.powTwo.divNat e.powTwo
  unfold Ready Literal.bucketTest test
  apply Prepared.readAt ht (tick_sub hh e) hl
  intro κ ix y j hy hj
  exact indicator_pt (((hj.modNat (hy.comp (e.powTwo.pull ix))).mulNat
    (hy.comp (b.pull ix))).decNatEq (hy.comp (hz.countNat.pull ix)))

theorem Ready.sameTest (ht : PT R x (fun i => ticks (t i).val))
    (hh : PT R x (fun i => ticks (h i))) (hu : PT R x (fun i => ticks (u i).val)) :
    Ready R x (label) (fun i => Literal.sameTest (t i) (h i) (u i)) := by
  unfold Ready Literal.sameTest test
  apply Prepared.blockAt ht hh (K := fun _ => 0) (PT.const ht.input _)
  intro κ ix y l r u hy hl hr _
  have g := hy.comp (hu.countNat.pull ix)
  exact indicator_pt ((hl.countNat.decNatLe g).decAnd (g.decNatLe hr.countNat))

theorem residue_pt (a : Bool) (hl : PT R x (fun i => ticks (l i))) :
    PT R x (fun i => field (residue (l i) a)) := by
  have v := (tick_sub hl (b := fun _ => 1) (PT.const hl.input _)).powTwo
  cases a
  · exact v
  · exact v.subNat (PT.const hl.input (field 1))

theorem Ready.neighborTest (b : Bool) (hH : PT R x (fun i => ticks (H i)))
    (ht : PT R x (fun i => ticks (t i).val)) (hh : PT R x (fun i => ticks (h i)))
    (hu : PT R x (fun i => ticks (u i).val)) (hm : PT R x (fun i => ticks (m i)))
    (hd : PT R x (fun i => ticks (d i).val)) :
    Ready R x (label) (fun i => Literal.neighborTest (t i) (h i) (u i) (d i) b) := by
  have cap := Catalog.cap_pt hm
  unfold Literal.neighborTest
  apply Ready.both
  · unfold Ready test
    apply Prepared.readAt hu hh cap
    intro κ ix y v hy hv
    exact indicator_pt ((hv.modNat (hy.comp (hd.powTwo.pull ix))).decNatEq
      (hy.comp ((residue_pt (!b) hd).pull ix)))
  apply Ready.both
  · unfold Ready test
    apply Prepared.readAt ht hh cap
    intro κ ix y v hy hv
    have rr := PT.shiftRecord b (hy.comp (hH.countNat.pull ix)) (hy.comp (hh.countNat.pull ix))
      (hy.comp (cap.countNat.pull ix)) hv (hy.comp (hd.pull ix))
    have test := (Catalog.half_pt hd).countNat.ltNat hm.countNat
    exact indicator_pt ((hy.comp (test.pull ix)).decAnd rr)
  exact Ready.sameTest hu (minimum (tick_add hh hd) (succ hH)) ht

end IntervalSums.Machine.Single
