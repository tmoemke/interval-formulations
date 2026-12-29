/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineYieldAssemble
public import IntervalSums.MachineLPJointAux

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The complete supplemental families for the two scalar LP branches -/
namespace IntervalSums.Machine.GramLP
open Signed.Gram ReaderData Single TurnRead.Physical.Direct
open TurnRead.Physical.Build.Closed

set_option maxHeartbeats 850000
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option quotPrecheck false
noncomputable section

variable {ι : Type} {R n M : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)}
    [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)] [∀ i, DecidableEq (Z i)]
    {z : (i : ι) → Z i} {w : ι → Bool}

local notation "label" => fun i (t : (p i).Tuple) => LPPT.tuple (p i).sk (p i).ak t

theorem supCoded (g : Yield.Rows) (hμ : ∀ i j, 0 ≤ (p i).μ j) (hn : ∀ i, 2 ≤ n i)
    (h : PT R x (fun i => (p i).input))
    (hu : Bound R (fun i => expansion (n i) (p i).power (p i).ε))
    (hs : ∀ i, (p i).direct = false) :
    Auxiliary R x p (fun i => (p i).codedSup (hμ i) (p i).physicalOrder) :=
  supCodedOfPairs g hμ hn h hu hs (fun hr => pairAux g hμ h (codedOrder h) hr)

end
end IntervalSums.Machine.GramLP
