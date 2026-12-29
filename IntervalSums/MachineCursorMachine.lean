/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineCursorStep

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Running the perfect pivot descent on tape -/
namespace IntervalSums.Machine.Physical.Cursor
open Comparison.Pivot.Band Anchor.Search Words.Dimensions Words.Threshold
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {ι : Type} {R a i j : ι → ℕ} {u : ι → Pos} {x : ι → Machine.Tape}

def code (u : Pos) :=
  Frame.encode (ticks u.height) (Frame.encode (ticks u.offset) (Frame.encode (ticks u.base) [u.found]))

theorem step_pt (hi : PT R x (fun k => ticks (i k))) (hj : PT R x (fun k => ticks (j k)))
    (h : PT R x (fun k => code (u k))) (hb : Bound R (fun k => 2^(u k).height)) :
    PT R x (fun k => code (step (i k) (j k) (u k))) := by
  have hh := h.left
  have ho := h.right.left
  have hr := h.right.right.left
  have hf := h.right.right.right
  have one := PT.const hi.input (ticks 1)
  have zero := PT.const hi.input (ticks 0)
  have d := tick_sub hh one
  have v := Single.perfect_pt d (hb.mono fun _ => Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  have g := tick_add ho one
  have m := tick_add g v
  have f := hf.ite (PT.const hi.input [true]) (hj.countNat.decNatEq ho.countNat)
  have left := d.pair (g.pair (hr.pair f))
  have right := d.pair (m.pair ((tick_add hr (tick_add v one)).pair f))
  have stop := zero.pair (ho.pair ((tick_add hr v).pair hf))
  have w := (hi.countNat.ltNat m.countNat).ite left right
  apply ((hh.countNat.decNatEq zero.countNat).ite h ((ho.countNat.ltNat hi.countNat).ite w stop)).eq
  intro k
  simp only [step,decide_eq_true_eq]
  split_ifs <;> simp only [code]
  all_goals cases he : (u k).found <;> (simp <;> grind)

theorem short {t : ι → ℕ} (ha : Bound R a) (hb : Bound R (fun k => 2^a k)) :
    Short R (fun k => code (scan (a k) (i k) (j k) (t k))) := by
  apply (((ha.scale 2).add (hb.scale 4)).inc 4).mono
  intro k
  obtain ⟨hl,hu,_⟩ := scan_spec (a k) (i k) (j k) (t k)
  simp only [code,Frame.length_encode,ticks,List.length_replicate,List.length_cons,List.length_nil]
  rw [perfect_size (a k)] at hu
  omega

theorem scan_pt (ha : PT R x (fun k => ticks (a k))) (hi : PT R x (fun k => ticks (i k)))
    (hj : PT R x (fun k => ticks (j k))) (hb : Bound R (fun k => 2^a k)) :
    PT R x (fun k => code (scan (a k) (i k) (j k) (a k))) := by
  let st := fun k t => Frame.encode (code (scan (a k) (i k) (j k) t))
    (Frame.encode (ticks (i k)) (ticks (j k)))
  have h0 : PT R x (fun k => st k 0) :=
    (ha.pair (PT.const ha.input (Frame.encode [] (Frame.encode [] [false])))).pair (hi.pair hj)
  let ix := fun k : (l : ι) × Fin (a l) => k.1
  have sc := short (t := fun k : (l : ι) × Fin (a l) => k.2.val)
    (i := i ∘ ix) (j := j ∘ ix) (ha.count_bound.pull ix) (hb.pull ix)
  have z := PT.id (sc.pair ((hi.pair hj).output.pull ix))
  have bd := (hb.pull ix).mono (g := fun k =>
    2^(scan (a (ix k)) (i (ix k)) (j (ix k)) k.2.val).height)
    (fun k => Nat.pow_le_pow_right (by decide) ((scan_spec ..).1.trans (Nat.sub_le _ _)))
  exact (ha.iter st h0 ((step_pt z.right.left z.right.right z.left bd).pair z.right)).left

theorem order_pt (ha : PT R x (fun k => ticks (a k))) (hi : PT R x (fun k => ticks (i k)))
    (hb : Bound R (fun k => 2^a k)) :
    PT R x (fun k => ticks ((perfect (a k)).orderAt 0 (i k))) :=
  (scan_pt ha hi hi hb).right.right.left.eq (fun _ => congrArg ticks (result ..).1)

theorem ancestor_pt (ha : PT R x (fun k => ticks (a k))) (hi : PT R x (fun k => ticks (i k)))
    (hj : PT R x (fun k => ticks (j k))) (hb : Bound R (fun k => 2^a k)) :
    TestsPT R x (fun k => (perfect (a k)).ancestor 0 (i k) (j k)) :=
  (scan_pt ha hi hj hb).right.right.right.decideBit.truth.iffBit (fun _ => (result ..).2)

end IntervalSums.Machine.Physical.Cursor
