/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachinePhysicalDescriptor

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Testing and printing one proposed descriptor -/
namespace IntervalSums.Machine.Physical
open Comparison Comparison.Pivot Comparison.Pivot.Band Anchor.Subdivision
open Catalog
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {ι : Type} {R a D d f s b U : ι → ℕ} {x : ι → Machine.Tape}
    {c : ι → Slice.Rational.Cell}
open Anchor Slice.Rational Single
variable {K : (i : ι) → Key (a i) (s i)} {w : (i : ι) → Proposal (D i) (s i) (b i)}
local notation "selected" => fun i => Anchor.Search.Requests.kept (perfect (a i)) (Subtype.val (K i))


def label (a D s b : ℕ) : Proposal D s b → Machine.Tape :=
  let v := Forest.code (maxTree a s b)
  pairKey v (pairKey v (vec (fun _ => off)))

theorem proposals_pt (ha : PT R x (fun i => ticks (a i))) (hD : PT R x (fun i => ticks (D i)))
    (hs : PT R x (fun i => ticks (s i))) (hb : PT R x (fun i => ticks (b i)))
    (h : Room R a D s b U) (hp : ∀ i, 0 < D i) :
    PT R x (fun i => table (label (a i) (D i) (s i) (b i))
      (proposals (a i) (D i) (s i) (b i) (hp i))) := by
  have tr := Forest.generate (h.trees ha hs hb) h.forest
  have o := offsets_pt hp hD (picks_pt hs hb) (h.des.mono (by
    intro i
    by_cases hz : 0 < picks (s i) (b i)
    · apply le_trans _ (Record.code_count (D := D i) (a i) (picks (s i) (b i)) (b i) hz
        (Nat.le_pow_clog (by decide : 1 < 2) (D i)))
      rw [Listing.count_eq,Enumeration.length , Fintype.card_prod]
      exact Nat.le_mul_of_pos_left _ Fintype.card_pos
    rw [Listing.count_eq,Fintype.card_fun,Nat.eq_zero_of_le_zero (Nat.le_of_not_gt hz),Fintype.card_fin,pow_zero]
    exact Nat.one_le_two_pow))
  exact tr.depProduct (tr.depProduct o)

theorem decode_pt (ha : PT R x (fun i => ticks (a i))) (hD : PT R x (fun i => ticks (D i)))
    (hd : PT R x (fun i => ticks (d i))) (hf : PT R x (fun i => ticks (f i)))
    (hc : PT R x (fun i => Cells.code (c i))) (hk : PT R x (fun i => mask ((K i).val)))
    (ht : PT R x (fun i => ticks (maxTree (a i) (s i) (b i))))
    (hq : PT R x (fun i => label (a i) (D i) (s i) (b i) (w i)))
    (hleft : ∀ i, (w i).1 ∈ Forest.trees (maxTree (a i) (s i) (b i)))
    (hright : ∀ i, (w i).2.1 ∈ Forest.trees (maxTree (a i) (s i) (b i)))
    (hpow : Bound R (fun i => 2^a i)) (hw : Bound R (fun i => 2^(f i+1)))
    (hg : ∀ i, 0 < s i → 2^a i ≤ s i * 2^b i) :
    PT R x (fun i => table (nameData (c i) (K i))
      (decode (c i) (K i) (d i) (f i) (w i)).toList) := by
  have hm := kept_pt ha hk hpow
  have hn := card_pt (perfect_pt ha hpow) hm
  have shape := Forest.valid ha hn hD ht hq.left hq.right.left hleft hright
  apply shape.split
  · apply (PT.const (ha.input.pull Subtype.val) []).eq
    intro i
    have e := (ScalePT.bit_false _).mp i.property
    simp only [decode]
    rw [dif_neg (fun h => e (by simpa only [retained_eq] using h.1))]
    rfl
  · let ix := fun i : {i // ScalePT.bit (Shape.Valid (a i) ((selected) i).card (D i)
        (w i).1 (w i).2.1) = true} => i.val
    have ok := fun i => (ScalePT.bit_true _).mp (show ScalePT.bit
      (Shape.Valid (a (ix i)) ((selected) (ix i)).card (D (ix i))
        (w (ix i)).1 (w (ix i)).2.1) = true from i.property)
    have z := assign_pt (ha.pull ix) (hD.pull ix) (hf.pull ix) (hm.pull ix)
      (hq.left.pull ix) (hq.right.left.pull ix) (hq.right.right.pull ix)
      (fun i => kept_le _ (hg (ix i))) (hpow.pull ix) ok
    have r := valid_pt (ha.pull ix) (hd.pull ix) (hf.pull ix) (hc.pull ix) (hm.pull ix)
      (hq.left.pull ix) (hq.right.left.pull ix) z (hpow.pull ix) (hw.pull ix) ok
    apply (r.ite (z.pair (PT.const z.input [])) (PT.const z.input [])).eq
    intro i
    simp only [ScalePT.bit_true,decode,ix]
    split <;> rfl

end
end IntervalSums.Machine.Physical
