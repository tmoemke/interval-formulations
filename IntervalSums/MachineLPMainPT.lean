/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineLPMain
public import IntervalSums.MachineLPFrameBuild

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Tape compilation of both main column families -/
namespace IntervalSums.Machine.GramLP
open Signed.Gram Signed.Gram.Parameters Upper Upper.Uniform
open TurnRead.Physical.Build.Closed Single
open Enumerate (Input)
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable {ι : Type} {R n M : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    {p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)}
    {w : ι → Bool}

variable [∀ i, DecidableEq (p i).Tuple]

theorem mainLocal_pt (hn : ∀ i, 2 ≤ n i)
    (h : PT R x (fun i => (p i).input))
    (hu : Bound R (fun i => expansion (n i) (p i).power (p i).ε))
    (hs : ∀ i, (p i).direct = true) :
    Auxiliary R x p (fun i => fullMain (p i).localPlan (p i).localGate) := by
  obtain ⟨_,hu',hr⟩ := bLocalRoom hn (fun _ => le_rfl) (fun i => (p i).he) (fun i => (p i).h1)
    hu (ScalarRaw.length (base_pt h)).count_bound hs
  exact mainLocal hn h hu hs ⟨frames h (localOrder h) (useMass h) (FrameBudget.ofRoom hu' hr)⟩

theorem mainCoded_pt (hn : ∀ i, 2 ≤ n i)
    (h : PT R x (fun i => (p i).input))
    (hu : Bound R (fun i => expansion (n i) (p i).power (p i).ε))
    (hs : ∀ i, (p i).direct = false) :
    Auxiliary R x p (fun i => codedMain (p i).physicalPlan (p i).physicalGate) := by
  obtain ⟨_,hu',hr⟩ := bCodedRoom hn (fun _ => le_rfl) (fun i => (p i).he) (fun i => (p i).h1)
    hu (ScalarRaw.length (base_pt h)).count_bound hs
  exact mainCoded hn h hu hs
    ⟨frames h (codedOrder h) (PT.const h.input [false]) (FrameBudget.ofRoom hu' hr)⟩

end
end IntervalSums.Machine.GramLP
