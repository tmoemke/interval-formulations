/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineEndTime
public import IntervalSums.MachineAnchorExact
public import IntervalSums.MachineSparseRequest

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Selecting the endpoint construction on the input tape -/
namespace IntervalSums.Machine.GramLP.Endpoint
open Lower Upper Signed.Gram Signed.Gram.Parameters
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {ι : Type} {R n K : ι → ℕ} {x : ι → Tape}
    {S A I Z : ι → Type}
    {p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)}
    [∀ i, Fintype (S i)] [∀ i, Fintype (A i)] [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    [∀ i, Fintype (Z i)] [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (A i)]
    [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (Z i)]
    [∀ i, DecidablePred (p i).P.initial] [∀ i, DecidablePred (p i).P.final]
    [∀ i j s a t, Decidable ((p i).P.transition j s a t)]


open TurnRead.Physical

/-- Only the coordinates use auxiliary masses. Both inclusions refer
to the probability measure and exponent specified in the input. -/
theorem sparse (he : Evaluates p)
    (hμ : ∀ i j, 0 < (p i).μ j) (hs : ∀ i, ∑ j, (p i).μ j = 1) (hn : ∀ i, 2 ≤ n i)
    (h : PT R x (fun i => (p i).input)) (hK : PT R x (fun i => field (K i)))
    (ha : ∀ i, HeightCap (p i).P.query (Scale.levels (p i).P (p i).model) (K i))
    (hu : Bound R (fun i => expansion (n i) (choice p K i) (p i).ε))
    (hd : ∀ i, special (p i) (K i) = true) :
    ∃ out, PT R x out ∧ ∀ i, Result (p i) (K i) (out i) := by
  obtain ⟨out,ht,ho⟩ := modified he hn h hK hu hd
  refine ⟨out,ht,fun i => ?_⟩
  have hx := (p i).representative_exact (ha i) (mesh _ _ (hd i))
  have hf := location _ _ (hd i)
  have hy := (revised (p i) (K i)).anchor_formulation (mass (p i) (K i))
    (p i).μ (p i).power.real (hμ i) (hs i) (hn i) hf.1 hf.2 (.inr hx)
  exact ⟨_,ho i,hy.1,hy.2.trans (revised_count _ _ (hd i))⟩

theorem construct (he : Evaluates p)
    (hμ : ∀ i j, 0 < (p i).μ j) (hs : ∀ i, ∑ j, (p i).μ j = 1) (hn : ∀ i, 2 ≤ n i)
    (h : PT R x (fun i => (p i).input)) (hK : PT R x (fun i => field (K i)))
    (ha : ∀ i, HeightCap (p i).P.query (Scale.levels (p i).P (p i).model) (K i))
    (hu : Bound R (fun i => expansion (n i) (choice p K i) (p i).ε)) :
    ∃ out, PT R x out ∧ ∀ i, Result (p i) (K i) (out i) := by
  apply splitOutput (b := fun i => special (p i) (K i)) (change_pt h hK)
  · let ix := fun i : {j // special (p j) (K j) = false} => i.val
    exact ordinary (p := fun i => p (ix i)) (K := K ∘ ix) (eval_pull he ix)
      (fun i => hμ (ix i)) (fun i => hs (ix i)) (fun i => hn (ix i))
      (h.pull ix) (hu.pull ix) (fun i => i.property)
  let ix := fun i : {j // special (p j) (K j) = true} => i.val
  exact sparse (p := fun i => p (ix i)) (K := K ∘ ix) (eval_pull he ix)
    (fun i => hμ (ix i)) (fun i => hs (ix i)) (fun i => hn (ix i))
    (h.pull ix) (hK.pull ix) (fun i => ha (ix i)) (hu.pull ix) (fun i => i.property)

end
end IntervalSums.Machine.GramLP.Endpoint
