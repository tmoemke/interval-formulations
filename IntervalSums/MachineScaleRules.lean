/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineScaleStep
public import IntervalSums.MachineOrdChecks

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Uniform tests of the decorated grammar from the prepared scalar input

The three tests compile at every additional input index used by
the candidate generator, including the two optional child tags.
-/
namespace IntervalSums.Machine
open Enumerate Packets Protocol Geometry Words.Dimensions Words.Threshold

variable {ι : Type} {R n H e m k d l j u v r : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {P : (i : ι) → Instance (n i) (A i) (S i) (I i) (Z i)}
    {L : (i : ι) → Levels (I i) (H i)} {w : (i : ι) → Z i → ℝ}
    {D : (i : ι) → PriceData (P i) (L i) (w i)}
    {zs : (i : ι) → Input (Z i)} {tag : (i : ι) → Protocol.Tag (n i) (m i)}
    [∀ i, Fintype (Z i)]

theorem PT.rules (h : PT R x (fun i => ScalePT.prices (D i) (zs i)))
    (hn : PT R x (fun i => ticks (n i))) (hm : PT R x (fun i => ticks (m i))) :
    OrdPT.Checks R x (fun i => Protocol.rules (P i) (L i) (w i) (m i)) where
  root ix _ _ _ ht :=
    PT.checkRoot (fun v => P (ix v)) (fun v => L (ix v)) (fun v => w (ix v)) ht
  leaf ix _ _ _ _ _ _ z hl hu ht :=
    PT.checkLeaf (z.comp (h.pull ix)) (z.comp (hn.pull ix)) (z.comp (hm.pull ix)) ht hl hu
  node ix _ _ _ _ _ _ _ _ _ _ _ z he hl hj hu ht hp hq :=
    PT.checkNode (z.comp (h.pull ix)) (z.comp (hn.pull ix)) (z.comp (hm.pull ix))
      ht he hl hj hu hp hq

end IntervalSums.Machine
