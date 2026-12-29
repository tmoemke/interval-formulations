/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachinePhysicalRetained
public import IntervalSums.MachinePhysicalCompatible

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Checking leaf bounds and unpacking offsets -/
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
open Single Slice.Rational Words.Dimensions
variable {n : ι → ℕ} {u v : (i : ι) → LeafName (n i) (D i) (f i)}

variable {p : ι → Machine.Tape} {k t : ι → ℕ} {o : (i : ι) → Anchor.Offset (D i)}

def off {D : ℕ} : Anchor.Offset D → Machine.Tape := opt (pairKey fin fin)

theorem mk_pt (refineFlag : Bool)
    (hn : PT R x (fun i => ticks (n i))) (hd : PT R x (fun i => ticks (D i)))
    (hf : PT R x (fun i => ticks (f i))) (hp : PT R x p)
    (hk : PT R x (fun i => ticks (k i))) (ht : PT R x (fun i => ticks (t i))) :
    PT R x (fun i => leaf (Record.leaf (n i) (D i) (f i) (p i) (k i) (t i) refineFlag)) := by
  have one := PT.const hp.input (ticks 1)
  have hc := hp.bitLength.countNat.decNatLe (tick_add hf one).countNat
  have ha := (PT.const hp.input (field 0)).ltNat ht.countNat
  have hb := (tick_add hk ht).countNat.decNatLe (tick_add hn one).countNat
  have hu := ht.countNat.decNatLe (GramLP.fourth hd.countNat)
  have hv := ht.countNat.decNatEq one.countNat
  have hq := (PT.const hp.input [refineFlag]).decideBit.truth
  have hz : TestsPT R x (fun _ => refineFlag = false) := PT.const hp.input _
  have g := hc.truth.andBit (ha.truth.andBit (hb.truth.andBit
    ((hq.impBit hu.truth).andBit (hz.impBit hv.truth))))
  have y := hp.pair (hk.pair (ht.pair (PT.const hp.input [refineFlag])))
  apply (g.ite y (PT.const hp.input (Frame.encode [] (Frame.encode [] (Frame.encode (ticks 1) [false]))))).eq
  intro i
  simp only [ScalePT.bit_true,Record.leaf]
  split <;> rfl

theorem unpack_pt (hn : PT R x (fun i => ticks (n i))) (hd : PT R x (fun i => ticks (D i)))
    (hf : PT R x (fun i => ticks (f i))) (hk : PT R x (fun i => ticks (k i)))
    (hp : PT R x p) (ho : PT R x (fun i => off (o i))) :
    PT R x (fun i => leaf (Record.unpack (n i) (D i) (f i) (k i) (p i) (o i))) := by
  apply ho.byOption
  · intro κ ix he
    exact (mk_pt false hn hd hf hp hk (t := fun _ => 1) (PT.const hp.input _)).pull ix |>.eq
      (by intro i; simp only [Function.comp_apply,he,Record.unpack])
  · intro κ ix v he hv
    have hl := Words.Threshold.tick_sub (hk.pull ix) hv.left
    have hr := tick_add (tick_add hv.left (b := fun _ => 1) (PT.const hv.input _)) hv.right
    exact (mk_pt true (hn.pull ix) (hd.pull ix) (hf.pull ix) (hp.pull ix) hl hr).eq
      (by intro i; simp only [Function.comp_apply,he,Record.unpack])

def offsets (D s : ℕ) (hD : 0 < D) : Listing (Fin s → Anchor.Offset D) :=
  let v := Listing.fins (D^4) (pow_pos hD _)
  (v.prod v).option.power s

theorem offsets_pt (hD : ∀ i, 0 < D i) (hd : PT R x (fun i => ticks (D i)))
    (hs : PT R x (fun i => ticks (s i))) :
    Listing.Generates R x (fun i => offsets (D i) (s i) (hD i)) := by
  apply Listing.Generates.pi hs
  intro κ ix j y hy _
  have g := Listing.Generates.fins (fun i => pow_pos (hD (ix i)) 4)
    (GramLP.fourth (hy.comp (hd.pull ix)).countNat)
  exact (g.prod g).option

end
end IntervalSums.Machine.Physical
