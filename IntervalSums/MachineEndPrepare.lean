/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineEndRequest
public import IntervalSums.MachineAnchorRows

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Writing the modified request and bounding the two branches -/
namespace IntervalSums.Machine.GramLP.Endpoint
open Lower Upper Signed.Gram Signed.Gram.Parameters
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {ι : Type} {R n K : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type}
    {p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)}


theorem revised_pt (h : PT R x (fun i => (p i).input)) (hK : PT R x (fun i => field (K i))) :
    PT R x (fun i => (revised (p i) (K i)).input) := by
  have g := order_pt (p := fun i => (p i).power) h.left hK (inverse h)
  exact g.countNat.natRat.pair ((representativeRows h).pair (base_pt (p := p) h))

def choice (p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)) (K : ι → ℕ) (i : ι) :=
  power (p i).power (n i) (K i) (1/(p i).ε)

theorem revised_bound
    (hu : Bound R (fun i => expansion (n i) (choice p K i) (p i).ε))
    (hs : ∀ i, special (p i) (K i) = true) :
    Bound R (fun i => expansion (n i) (revised (p i) (K i)).power (revised (p i) (K i)).ε) := by
  apply hu.mono
  intro i
  have h := hs i
  unfold special at h
  rw [choice,power,if_pos h]

theorem original_bound
    (hu : Bound R (fun i => expansion (n i) (choice p K i) (p i).ε))
    (hs : ∀ i, special (p i) (K i) = false) :
    Bound R (fun i => expansion (n i) (p i).power (p i).ε) := by
  apply hu.mono
  intro i
  have h := hs i
  unfold special at h
  rw [choice,power,h]
  exact le_rfl

theorem revised_eval (he : Evaluates p) :
    Evaluates (fun i => revised (p i) (K i)) := he

end
end IntervalSums.Machine.GramLP.Endpoint
