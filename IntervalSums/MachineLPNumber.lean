/- SPDX-License-Identifier: Apache-2.0 -/
import IntervalSums.MachineReaderModel
import IntervalSums.MachineAddressPT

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
