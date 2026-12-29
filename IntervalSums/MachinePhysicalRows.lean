/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineWalkOutput

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Generating all physical rows, including the zero budget -/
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

open ReaderData Single

def rows (c : Slice.Rational.Cell) (a D d f s b U : ℕ) (hD : 0 < D)
    (hcover : 0 < s → 2^a ≤ s * 2^b) :
    Enumerate.Input (Slice.Row a D d f c.real s b U) :=
  sigmaOrder (keys (perfect a).size s) fun k =>
    prodOrder (descriptors c k D d f b hD hcover) (Walk.values k b U hcover)

theorem rows_pt (hc : PT R x (fun i => Cells.code (c i)))
    (ha : PT R x (fun i => ticks (a i))) (hD : PT R x (fun i => ticks (D i)))
    (hd : PT R x (fun i => ticks (d i))) (hf : PT R x (fun i => ticks (f i)))
    (hs : PT R x (fun i => ticks (s i))) (hb : PT R x (fun i => ticks (b i)))
    (hU : PT R x (fun i => ticks (U i))) (hroom : Room R a D s b U)
    (hDpos : ∀ i, 0 < D i) (hcover : ∀ i, 0 < s i → 2^a i ≤ s i * 2^b i)
    (hwidth : Bound R (fun i => 2^(f i+1))) :
    PT R x (fun i => table row (rows (c i) (a i) (D i) (d i) (f i) (s i) (b i) (U i)
      (hDpos i) (hcover i)).data) := by
  have v := keys_pt (perfect_pt ha hroom.pivots) hs (hroom.full.mono fun i =>
    Nat.pow_le_pow_right (by decide) (by rw [perfect_size]; exact Nat.sub_le _ _))
  refine PT.sigmaNames (q := fun i k => prodOrder
    (descriptors (c i) k (D i) (d i) (f i) (b i) (hDpos i) (hcover i))
    (Walk.values k (b i) (U i) (hcover i)))
    (g := fun i k => pairKey (nameData (c i) k) (fun z => entries z.val)) v ?_
  intro κ ix t y hy ht
  have h := hroom.pull ix
  have la := hy.comp (ha.pull ix)
  have ls := hy.comp (hs.pull ix)
  have lb := hy.comp (hb.pull ix)
  have u := descriptors_pt (K := t) (hy.comp (hc.pull ix)) la (hy.comp (hD.pull ix))
    (hy.comp (hd.pull ix)) (hy.comp (hf.pull ix)) ls lb ht h
    (fun k => hDpos (ix k)) (fun k => hcover (ix k)) (hwidth.pull ix)
  have w := Walk.values_pt (q := t) la ls lb (hy.comp (hU.pull ix)) ht h (fun k => hcover (ix k))
  exact u.depProduct w

end
end IntervalSums.Machine.Physical
