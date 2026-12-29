/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineVectorGraph
public import IntervalSums.MachineDyadicSolve

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Vector formulation input without a slot map

The LP and the signed algorithm use the same underlying graph.
The preprocessing uses only this graph to compute the slot map.
-/

namespace IntervalSums.Machine.VectorLP
open Words

def raw {V G Y C I D A : Type} {n : Nat} (p : Signed V G Y C I D A n) :=
  Frame.encode p.graph (Frame.encode (table p.key p.qs.data)
    (Frame.encode (ratField p.ε) (Frame.encode
      (Dyadic.coords (Dyadic.raw p.key p.Z.a p.Z.b p.Z.scale) p.cs.data p.qs.data)
      (table (address p) p.ds.data))))

variable {ι : Type} {R n : ι → ℕ} {x : ι → Tape}
    {V G Y C I D A : ι → Type} [∀ i, Fintype (G i)] [∀ i, Fintype (C i)]
    {p : (i : ι) → Signed (V i) (G i) (Y i) (C i) (I i) (D i) (A i) (n i)}

theorem raw_pt (h : PT R x (fun i => raw (p i))) :
    PT R x (fun i => data (p i).canonical) := by
  unfold raw at h
  have t := Dyadic.slotsPT (fun i => network (p i) 0 (fun _ _ => 0)) h.left
  exact h.left.pair (h.right.left.pair (h.right.right.left.pair
    (t.pair h.right.right.right)))

theorem raw_eq_pt (hg : ∀ i, (p i).X.g = CutSize.slots (p i).greatest)
    (h : PT R x (fun i => raw (p i))) : PT R x (fun i => data (p i)) := by
  apply (raw_pt h).eq
  intro i
  unfold data
  rw [hg i]
  rfl

end IntervalSums.Machine.VectorLP
