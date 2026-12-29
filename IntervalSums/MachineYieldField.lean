/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineYieldKeys
public import IntervalSums.MachineSingleMasks

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The cut positions and the rational price of one test -/
namespace IntervalSums.Machine.GramLP
open Signed.Gram ReaderData Single TurnRead.Physical.Direct

set_option maxHeartbeats 650000
set_option synthInstance.maxSize 65536
noncomputable section

variable {ι : Type} {R n : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)}
    [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)] [∀ i, DecidableEq (Z i)]
    {z : (i : ι) → Z i} {w : ι → Bool} {τ : (i : ι) → Tag (n i) (p i).m}

theorem addressLevel (hz : PT R x (fun i => (p i).address (z i))) :
    PT R x (fun i => ticks ((p i).F.level (z i))) :=
  hz.right.right.left

theorem addressCut (j : Fin 3) (hn : PT R x (fun i => ticks (n i)))
    (hz : PT R x (fun i => (p i).address (z i))) :
    PT R x (fun i => ticks (Literal.cut (p i).F (z i) j).val) := by
  unfold Request.address ScalePT.row at hz
  have hc := PT.scaleCut (f := fun i a => (p i).F.cuts a (z i)) j
    hz.right.right.right.right.right.right
  exact (hc.modNat (succ hn).countNat).ticksNat
    (hn.count_bound.mono (fun _ => Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))))

theorem addressPrice (he : Evaluates p)
    (h : PT R x (fun i => (p i).input)) (hz : PT R x (fun i => (p i).address (z i)))
    (ht : PT R x (fun i => Yield.name (τ i))) :
    PT R x (fun i => ratField (Literal.price (p i).F (z i) (τ i))) := by
  have hm := depth_pt 17 (inverse h)
  have hh := addressLevel hz
  have b := ht
  unfold Yield.name at b
  have hl := bands_pt (sel := fun i => (τ i).1) (planHeight h) hm hh b.right.left
    (Yield.atSide b.left)
  exact Yield.price (D := fun i => (p i).F) (code := fun i => (p i).code) (z := z)
    he hz.right.left hz.right.right.right hh hm ht hl
    (fun a => distance_pt (sel := fun i => (τ i).1) a (planHeight h) hm hh b.right.left
      (Yield.atSide b.left a))

end
end IntervalSums.Machine.GramLP
