/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLPMasked

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Generating all ordinary and compressed markings -/
namespace IntervalSums.Machine.Physical
open Comparison Comparison.Pivot.Band Anchor.Subdivision
open Catalog Single ReaderData Words.Dimensions Slice.Rational
open Enumerate (Input)
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {ι : Type} {R n a D d f t : ι → ℕ} {x : ι → Machine.Tape}

def smalls (a D f t : ℕ) : Input (Record.Answers a D f t) :=
  sigmaOrder (keys (perfect a).size 2)
    (fun K => assigned K.val (prodOrder (leaves (perfect a).size D f) (finOrder t)))

def markings (a D d f : ℕ) : Input (Slice.Marking a D d f) := smalls a D f (2^d)

def panel {a D f t : ℕ} (e : Fin t → Machine.Tape) : Record.Answers a D f t → Machine.Tape :=
  sigmaKey (fun K => mask K.val) (fun K => masked (pairKey leaf e) K.val)

theorem panel_inj {a D f t : ℕ} {e : Fin t → Machine.Tape} (he : Function.Injective e) :
    Function.Injective (panel (a := a) (D := D) (f := f) e) :=
  sigma_inj (fun _ _ h => Subtype.ext (mask_inj h))
    (fun K => masked_inj (pair_inj leaf_inj he) K.val)

theorem marking_inj {a D d f : ℕ} :
    Function.Injective (marking (a := a) (D := D) (d := d) (f := f)) :=
  panel_inj (a := a) (D := D) (f := f) (e := fun j : Fin (2^d) => field j.val)
    (fun _ _ h => Fin.ext (Path.Counter.field_inj h))

theorem small_inj {a D f n : ℕ} :
    Function.Injective (small (a := a) (D := D) (f := f) (n := n)) :=
  panel_inj (a := a) (D := D) (f := f) (e := fin (n := n)) fin_inj

theorem panel_pt {e : (i : ι) → Fin (t i) → Machine.Tape}
    (ha : PT R x (fun i => ticks (a i))) (hD : PT R x (fun i => ticks (D i)))
    (hf : PT R x (fun i => ticks (f i))) (ht : PT R x (fun i => table (e i) (List.finRange (t i))))
    (hpow : Bound R (fun i => 2^(2^a i))) (hdepth : Bound R (fun i => 2^(f i+1))) :
    PT R x (fun i => table (panel (e i)) (smalls (a i) (D i) (f i) (t i)).data) := by
  let N := fun i => (perfect (a i)).size
  have hn : PT R x (fun i => ticks (N i)) :=
    (Words.Threshold.tick_sub (ha.powTwo.ticksNat (hpow.mono (fun _ => Nat.lt_two_pow_self.le)))
      (b := fun _ => 1) (PT.const ha.input _)).eq (by intro i; rw [show N i = _ from perfect_size (a i)])
  have hk := keys_pt hn (s := fun _ => 2) (PT.const ha.input _)
    (hpow.mono (by intro i; apply Nat.pow_le_pow_right (by decide); dsimp only [N]; rw [perfect_size]; exact Nat.sub_le _ _))
  have g := (leaves_pt hn hD hf hdepth).depProduct ht
  unfold smalls panel
  apply PT.sigmaNames (l := fun i => keys (N i) 2) hk
  intro κ ix K y hy hK
  letI : ∀ i, Fintype (LeafName (N (ix i)) (D (ix i)) (f (ix i))) :=
    fun i => Record.names _ _ _
  exact assigned_pt (K := fun i => (K i).val)
    (l := fun i => prodOrder (leaves (N (ix i)) (D (ix i)) (f (ix i))) (finOrder (t (ix i))))
    (hy.comp (hn.pull ix)) hK (fun i => (K i).property) (hy.comp (g.pull ix))

theorem smalls_pt
    (ha : PT R x (fun i => ticks (a i))) (hD : PT R x (fun i => ticks (D i)))
    (hf : PT R x (fun i => ticks (f i))) (ht : PT R x (fun i => ticks (t i)))
    (hpow : Bound R (fun i => 2^(2^a i))) (hdepth : Bound R (fun i => 2^(f i+1))) :
    PT R x (fun i => table small (smalls (a i) (D i) (f i) (t i)).data) :=
  panel_pt ha hD hf ht.finRows hpow hdepth

theorem markings_pt
    (ha : PT R x (fun i => ticks (a i))) (hD : PT R x (fun i => ticks (D i)))
    (hd : PT R x (fun i => ticks (d i))) (hf : PT R x (fun i => ticks (f i)))
    (hpow : Bound R (fun i => 2^(2^a i))) (hdepth : Bound R (fun i => 2^(f i+1)))
    (hreply : Bound R (fun i => 2^d i)) :
    PT R x (fun i => table marking (markings (a i) (D i) (d i) (f i)).data) := by
  have r := (hd.powTwo.ticksNat hreply).finRows
  exact panel_pt ha hD hf (r.tabulate (fun _ j => field j.val) r.localInput.left.countNat)
    hpow hdepth

end
end IntervalSums.Machine.Physical
