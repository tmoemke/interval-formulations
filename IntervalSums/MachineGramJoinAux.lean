/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineYieldSupplement
public import IntervalSums.MachineLPMain

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Combining the main and supplemental auxiliary readers -/
namespace IntervalSums.Machine.GramLP
open Signed.Gram TurnRead.Physical.Build.Closed
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable {ι : Type} {R n : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    {p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)}
    [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (A i)]

theorem joinLocal [d : ∀ i, DecidableEq (p i).Tuple] (hμ : ∀ i j, 0 ≤ (p i).μ j)
    (hm : Auxiliary R x p (fun i => fullMain (p i).localPlan (p i).localGate))
    (hs : Auxiliary R x p (fun i => (p i).localSup (hμ i) (p i).weighted (p i).directOrder)) :
    Auxiliary R x p (fun i => (p i).localM (hμ i)) := by
  have he : (fun i => (p i).localM (hμ i)) = fun i =>
      Sum.elim (fullMain (p i).localPlan (p i).localGate)
        ((p i).localSup (hμ i) (p i).weighted (p i).directOrder) := by
    funext i
    unfold Request.localM
    rw [localTests_eq]
    have eq : (tupleEquality : DecidableEq (p i).Tuple) = d i := Subsingleton.elim _ _
    rw [eq]
    rfl
  rw [he]
  exact hm.sum hs

theorem joinCoded [d : ∀ i, DecidableEq (p i).Tuple] (hμ : ∀ i j, 0 ≤ (p i).μ j)
    (hm : Auxiliary R x p (fun i => codedMain (p i).physicalPlan (p i).physicalGate))
    (hs : Auxiliary R x p (fun i => (p i).codedSup (hμ i) (p i).physicalOrder)) :
    Auxiliary R x p (fun i => (p i).codedM (hμ i)) := by
  have he : (fun i => (p i).codedM (hμ i)) = fun i =>
      Sum.elim (codedMain (p i).physicalPlan (p i).physicalGate)
        ((p i).codedSup (hμ i) (p i).physicalOrder) := by
    funext i
    unfold Request.codedM
    rw [codedTests_eq]
    have eq : (tupleEquality : DecidableEq (p i).Tuple) = d i := Subsingleton.elim _ _
    rw [eq]
    rfl
  rw [he]
  exact hm.sum hs

end
end IntervalSums.Machine.GramLP
