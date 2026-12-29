/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineYieldDirectReady
public import IntervalSums.MachineSingleSite
public import IntervalSums.MachineYieldRows

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Joining address, incidence and cost readers -/
namespace IntervalSums.Machine.GramLP
open Signed.Gram ReaderData Single TurnRead.Physical.Direct
open TurnRead.Physical.Build.Closed

set_option maxHeartbeats 150000
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option quotPrecheck false
noncomputable section

variable {ι : Type} {R n M : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} {p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)}
    [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)] [∀ i, DecidableEq (Z i)]
    {z : (i : ι) → Z i} {w : ι → Bool}

local notation "label" => fun i (t : (p i).Tuple) => LPPT.tuple (p i).sk (p i).ak t

theorem supLocal (g : Yield.Rows) (hμ : ∀ i j, 0 ≤ (p i).μ j) (hn : ∀ i, 2 ≤ n i)
    (h : PT R x (fun i => (p i).input))
    (hu : Bound R (fun i => expansion (n i) (p i).power (p i).ε))
    (hs : ∀ i, (p i).direct = true) :
    Auxiliary R x p (fun i => (p i).localSup (hμ i) (p i).weighted (p i).directOrder) := by
  obtain ⟨_,hb,hc⟩ := bLocalRoom hn (fun i => le_rfl) (fun i => (p i).he) (fun i => (p i).h1)
    hu (ScalarRaw.length (base_pt h)).count_bound hs
  have hr := Yield.Room.make hb hc
  have hw := useMass h
  have hM := localOrder h
  apply Auxiliary.join
  · exact directAux g hμ h hw hM hr
  apply Auxiliary.join
  · exact siteLocal g hμ h hM hw hr
  exact fees h hw hM.countNat

theorem supCodedOfPairs (g : Yield.Rows) (hμ : ∀ i j, 0 ≤ (p i).μ j) (hn : ∀ i, 2 ≤ n i)
    (h : PT R x (fun i => (p i).input))
    (hu : Bound R (fun i => expansion (n i) (p i).power (p i).ε))
    (hs : ∀ i, (p i).direct = false)
    (hp : Yield.Room R (fun i => (p i).m) (fun i => (p i).physicalOrder) true →
      Auxiliary R x p (fun i j => (p i).codedSup (hμ i) (p i).physicalOrder
        (.inr (.inr (.inl j))))) :
    Auxiliary R x p (fun i => (p i).codedSup (hμ i) (p i).physicalOrder) := by
  obtain ⟨_,hb,hc⟩ := bCodedRoom hn (fun i => le_rfl) (fun i => (p i).he) (fun i => (p i).h1)
    hu (ScalarRaw.length (base_pt h)).count_bound hs
  have hr := Yield.Room.make hb hc
  have hM := codedOrder h
  apply Auxiliary.join
  · exact siteCoded g hμ h hM hr
  apply Auxiliary.join
  · exact overlap h
  apply Auxiliary.join
  · exact hp hr
  exact fees (w := fun _ => false) h (PT.const h.input _) hM.countNat

end
end IntervalSums.Machine.GramLP
