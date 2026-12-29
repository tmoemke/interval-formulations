/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineScaleCoord
public import IntervalSums.MachineLookupPT

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Preparing the records used for scalar prices

A raw address refers by name to a query and carries a rational weight
and three cut positions. The cache and a scan of the named queries
supply its level and transformed scale.
-/
namespace IntervalSums.Machine
open Enumerate

section
variable {n : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    (d : Data P) (key : I → Tape)

def ScalePT.queries (q : Input I) := assoc key (fun j => ratField (d.scale j)) q.data

def ScalePT.raw (w : Z → ℚ) (z : Z) :=
  Frame.encode (key (d.index z)) (Frame.encode (ratField (w z))
    (ScalePT.cuts (fun a => d.cuts a z)))

def ScalePT.addresses (w : Z → ℚ) (zs : Input Z) :=
  table (ScalePT.raw d key w) zs.data
end

variable {ι : Type} {R n : ι → ℕ} {x : ι → Tape} {ε : ι → ℚ}
    {S A I Z : ι → Type} {P : (i : ι) → Instance (n i) (A i) (S i) (I i) (Z i)}
    {d : (i : ι) → Data (P i)} {key : (i : ι) → I i → Tape}
    {q : (i : ι) → Input (I i)} {w : (i : ι) → Z i → ℚ}
    {zs : (i : ι) → Input (Z i)}

theorem PT.namedScales (h : PT R x (fun i => ScalePT.queries (d i) (key i) (q i))) :
    PT R x (fun i => table (fun a => ratField ((d i).scale a)) (q i).data) := by
  unfold ScalePT.queries assoc at h
  exact h.tabulate _ h.localInput.left.right

variable [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]

theorem PT.preparePrices (hn : ∀ i, 0 < n i) (he : ∀ i, 0 < ε i) (he' : ∀ i, ε i ≤ 1)
    (hk : ∀ i, Function.Injective (key i))
    (ht : PT R x (fun i => ScalePT.encode ((d i).table (ε i) (q i))))
    (hq : PT R x (fun i => ScalePT.queries (d i) (key i) (q i)))
    (ha : PT R x (fun i => ScalePT.addresses (d i) (key i) (w i) (zs i))) :
    PT R x (fun i => ScalePT.prices
      ((d i).prices (ε i) (q i) (hn i) (he i) (he' i) (w i)) (zs i)) := by
  unfold ScalePT.addresses at ha
  unfold ScalePT.queries at hq
  let idx := fun j : StepIndex (fun i => (zs i).data) => j.1
  let r := record (fun i => (zs i).data)
  have z := ha.localInput
  have a := z.left
  unfold ScalePT.raw at a
  have value := (z.right.comp (hq.pull idx)).lookup (v := fun j => (d j.1).index (r j))
    a.left (fun j _ h => hk j.1 h) (fun j => (q j.1).nodup) (fun j => (q j.1).complete _)
  have read := (z.right.comp (ht.pull idx)).scaleEntry value
  unfold ScalePT.entry at read
  unfold ScalePT.prices
  exact ha.tabulate _ (read.right.right.pair (a.right.left.pair (read.left.pair a.right.right)))

end IntervalSums.Machine
