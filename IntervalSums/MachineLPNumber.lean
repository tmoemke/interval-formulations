/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineReaderModel
public import IntervalSums.MachineAddressPT

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Numbering reader objects by their position in an input enumeration -/
namespace IntervalSums.Machine
open Enumerate (Input)

variable {ι : Type} {R : ι → ℕ} {x : ι → Tape}

theorem PT.number {A : ι → Type} [∀ i, DecidableEq (A i)]
    {l : (i : ι) → Input (A i)} {e : (i : ι) → A i → Tape}
    {v : (i : ι) → A i}
    (h : PT R x (fun i => table (e i) (l i).data))
    (g : PT R x (fun i => e i (v i))) (he : ∀ i, Function.Injective (e i)) :
    PT R x (fun i => ReaderData.number (l i) (v i)) := by
  unfold table at h
  exact (h.index g).eq (fun i => by rw [idxOf_encode (e i) (fun _ _ h => he i h)]; rfl)

end IntervalSums.Machine
