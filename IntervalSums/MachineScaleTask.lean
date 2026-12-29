/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineScalePending

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Assembling a routed packet from the scalar tag
-/
namespace IntervalSums.Machine
open Enumerate Packets Protocol Geometry Words.Dimensions Words.Threshold

variable {ι : Type} {R n H e m k d l j u v r : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {P : (i : ι) → Instance (n i) (A i) (S i) (I i) (Z i)}
    {L : (i : ι) → Levels (I i) (H i)} {w : (i : ι) → Z i → ℝ}
    {D : (i : ι) → PriceData (P i) (L i) (w i)}
    {zs : (i : ι) → Input (Z i)} {tag : (i : ι) → Protocol.Tag (n i) (m i)}
    [∀ i, Fintype (Z i)]

theorem PT.tagTask (p : Fin 96) (t : Fin 3)
    (P : (i : ι) → Instance (n i) (A i) (S i) (I i) (Z i))
    (L : (i : ι) → Levels (I i) (H i)) (w : (i : ι) → Z i → ℝ)
    (l : ι → ℕ) (ht : PT R x (fun i => Catalog.tag (tag i)))
    (hm : PT R x (fun i => ticks (m i))) (he : PT R x (fun i => ticks (e i)))
    (hk : PT R x (fun i => ticks (k i))) (hd : PT R x (fun i => ticks (d i)))
    (hk' : ∀ i, k i < Full.cap (m i)) (hd' : ∀ i, d i ≤ k i + (m i - k i/2)) :
    PT R x (fun i => ScalePT.packet
      (task (P i) (L i) (w i) (tag i) (e i) (l i) (k i) (d i) p t)) := by
  let pickAt := fun i => pick (k i) 0 p t
  let keys := fun i => pendingAt (m i) (k i) (e i) (d i) (tag i).2.2.val (pickAt i)
  let idx := fun j : StepIndex (fun i => (keys i).sort) => j.1
  have b := PT.patternIndex p t hk
  have s := PT.markKeys hm he hk hd b ht hk'
  have row := (ht.tagFamily p t).sliceRow (k := fun i => ⟨k i,hk' i⟩) hk hd hd'
  have z := s.localInput
  have v := PT.markThreshold (z.right.comp (hm.pull idx)) (z.right.comp (he.pull idx))
    (z.right.comp (hk.pull idx)) (z.right.comp (hd.pull idx)) (z.right.comp (b.pull idx)) z.left
  have claim := PT.unpackMark (z.right.comp (s.pull idx)) (z.right.comp (row.pull idx))
    z.left (fun j => (Finset.mem_sort _).mp (record_mem (fun i => (keys i).sort) j))
    (fun _ => fits ..)
  have f := (tick_sub (tick_add hk (tick_sub hm (Catalog.half_pt hk))) hd).countNat
  have start := he.tagOffset hd ht.tagTurns
  unfold ScalePT.packet
  apply f.pair
  apply start.pair
  apply s.pair
  apply s.tabulate
  apply (v.pair claim).eq
  intro j
  simp only [ScalePT.detail,task,Packets.read,dif_pos (hk' j.1),dif_pos (hd' j.1)]
  rfl

end IntervalSums.Machine
