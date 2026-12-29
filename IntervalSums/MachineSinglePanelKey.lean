/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachinePhysicalKey
public import IntervalSums.GramRationalPanel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Markings as optional leaf and value pairs -/
namespace IntervalSums.Machine.Physical
open Comparison Comparison.Pivot.Band Anchor.Subdivision
open Catalog

variable {a D d f n : ℕ}

def marking (u : Slice.Marking a D d f) :=
  Frame.encode (mask u.1.val) (vec (fun _ => opt (pairKey leaf (fun v => field v.val)))
    (fun j => if h : j ∈ u.1.val then some (u.2 ⟨j,h⟩) else none))

def small (u : Σ K : {K : Finset (Fin (perfect a).size) // K.card ≤ 2},
    ↥K.val → LeafName (perfect a).size D f × Fin n) :=
  Frame.encode (mask u.1.val) (vec (fun _ => opt (pairKey leaf fin))
    (fun j => if h : j ∈ u.1.val then some (u.2 ⟨j,h⟩) else none))

end IntervalSums.Machine.Physical
