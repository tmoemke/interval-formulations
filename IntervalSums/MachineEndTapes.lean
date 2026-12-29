/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineEndPrint
public import IntervalSums.MachineEndWidth

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Corollary 6 on four tapes with no endpoint list supplied -/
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

/-- Compute the sharpest height cap without any extra input. -/
theorem tapes (he : Evaluates p)
    (hμ : ∀ i j, 0 < (p i).μ j) (hs : ∀ i, ∑ j, (p i).μ j = 1) (hn : ∀ i, 2 ≤ n i) :
    ∃ (q : SumProgram.Prog) (c : ℕ), ∀ i, Run (p i) (width (p i)) q c := by
  let a := fun i => width (p i)
  have h : PT (cost p a) (fun i => (p i).input) (fun i => (p i).input) :=
    PT.id (bShort _ _ _ _)
  have hu : Bound (cost p a) (fun i => expansion (n i) (choice p a i) (p i).ε) :=
    bExpansion _ _ _ _
  obtain ⟨out,ht,ho⟩ := construct he hμ hs hn h (width_pt h) (fun i => width_valid (p i)) hu
  exact finish ht ho

/-- Corollary 6. The bound holds simultaneously for every prescribed
set containing the endpoints, with the same machine and output. -/
theorem prescribed (he : Evaluates p)
    (hμ : ∀ i j, 0 < (p i).μ j) (hs : ∀ i, ∑ j, (p i).μ j = 1) (hn : ∀ i, 2 ≤ n i) :
    ∃ (q : SumProgram.Prog) (c : ℕ), ∀ i, ∀ B : Finset (Fin (n i+1)),
      (∀ j, ((p i).P.query j).a ∈ B ∧ ((p i).P.query j).b ∈ B) →
        Run (p i) B.card q c := by
  obtain ⟨q,c,hq⟩ := tapes he hμ hs hn
  exact ⟨q,c,fun i B hB => (hq i).mono
    (width_le (p i) (HeightCap.prescribed _ _ B hB))⟩

theorem by_queries (he : Evaluates p)
    (hμ : ∀ i j, 0 < (p i).μ j) (hs : ∀ i, ∑ j, (p i).μ j = 1) (hn : ∀ i, 2 ≤ n i) :
    ∃ (q : SumProgram.Prog) (c : ℕ), ∀ i,
      Run (p i) (min (n i+1) (2 * Fintype.card (I i))) q c := by
  obtain ⟨q,c,hq⟩ := tapes he hμ hs hn
  exact ⟨q,c,fun i => (hq i).mono (width_bounds (p i)).2⟩

end
end IntervalSums.Machine.GramLP.Endpoint
