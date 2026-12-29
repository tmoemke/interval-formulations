/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineGramJoinAux
public import IntervalSums.MachineGramBudgetJoin
public import IntervalSums.MachineYieldOutput

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Applying the score evaluator in each branch -/
namespace IntervalSums.Machine.GramLP
open Signed.Gram TurnRead.Physical.Build.Closed
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

theorem eval_pull {ι : Type} {n : ι → ℕ} {S A I Z : ι → Type}
    {p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)} (he : Evaluates p) {κ : Type} (ix : κ → ι) :
    Evaluates (fun i => p (ix i)) :=
  ScalePT.Evaluates.pull (score := fun i => (p i).d.score) (code := fun i => (p i).code) he ix

variable {ι : Type} {R n : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type} [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    {p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)}
    [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (A i)]

variable [∀ i, DecidableEq (Z i)]

theorem bindReaders (he : Evaluates p) (hμ : ∀ i j, 0 ≤ (p i).μ j)
    (h : PT R x (fun i => (p i).input))
    (hu : Bound R (fun i => expansion (n i) (p i).power (p i).ε))
    (hl : ∀ {κ : Type} (ix : κ → ι), (∀ i, (p (ix i)).direct = true) →
      Auxiliary (R ∘ ix) (x ∘ ix) (fun i => p (ix i))
        (fun i => (p (ix i)).localM (hμ (ix i))))
    (hc : ∀ {κ : Type} (ix : κ → ι), (∀ i, (p (ix i)).direct = false) →
      Auxiliary (R ∘ ix) (x ∘ ix) (fun i => p (ix i))
        (fun i => (p (ix i)).codedM (hμ (ix i)))) :
    Readers R x p hμ := by
  let ix := fun i : {j // (p j).direct = true} => i.val
  let iy := fun i : {j // (p j).direct = false} => i.val
  exact ⟨⟨hl ix (fun i => i.property),
    reportedLocal (p := fun i => p (ix i)) (eval_pull he ix)
      (fun i => hμ (ix i)) (h.pull ix) (hu.pull ix)⟩,
    ⟨hc iy (fun i => i.property),reportedCoded (p := fun i => p (iy i))
      (eval_pull he iy) (fun i => hμ (iy i)) (h.pull iy) (hu.pull iy)⟩⟩

end
end IntervalSums.Machine.GramLP
