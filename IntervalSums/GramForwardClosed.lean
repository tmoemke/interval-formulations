/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramForward
public import IntervalSums.GramEmit
public import IntervalSums.GramInputReaders
public import IntervalSums.PacketCommon

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Accuracy for all convex combinations of accepted words

The score reader on the exact shifts computes precisely the projection
used in the word LP. Its accuracy therefore holds for the printed matrix
independently of the tests used to decode other derivations.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed
open Classical Finset Flow Signed Signed.Gram Upper Upper.NamedKey Upper.NamedKey.GridFit Mixed

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option quotPrecheck false

noncomputable section

variable {n m M k : ℕ} {S A I Z C : Type} {P : Instance n A S I Z}
    [Fintype I] [Nonempty I] {μ : I → ℝ} (d : Gram.Input P μ)
    (ε : ℚ) (q : Enumerate.Input I) (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1)
    (hμ : ∀ i, 0 ≤ μ i) (weighted : Bool) (p : Exponent)

local notation "V₀" => d.model ε q hn he he'
local notation "Tuple" => TurnRead.Choice P V₀ k
local notation "Y₀" => score (k := k) d ε q hn he he' weighted m M
local notation "G₀" => TurnRead.base P V₀ k
local notation "K₀" => Full.cap m
local notation "T₀" => Direct.projection m M P V₀ μ hμ weighted

variable [Fintype S] [Fintype A] [Fintype Z] [DecidableEq A] [DecidableEq Z]
    [Fintype C] [DecidableEq C] (X : C → Test (TurnRead.Choice P (d.model ε q hn he he') k))
    [Fintype (TurnRead.Choice P (d.model ε q hn he he') k)] [Fintype (Grammar.Nodes n (d.model ε q hn he he').H (Scale.digits ε) k S)]
    [DecidableEq (Grammar.Nodes n ((d.model ε q hn he he')).H (Scale.digits ε) k S)]
    [DecidablePred (TurnRead.base P (d.model ε q hn he he') k).root]
    [Fintype (Legal (TurnRead.base P (d.model ε q hn he he') k))]

include hμ
theorem forward (hk : K₀ ≤ k) (hε : 0 < (ε : ℝ)) (hε' : (ε : ℝ) ≤ 1)
    (hμ' : ∀ i, 0 < μ i) (hs : ∑ i, μ i = 1) (hM : 0 < M)
    (hm : 96192 ≤ (2:ℝ)^m * (ε : ℝ))
    (hcase : (weighted = true ∧ Anchor.AtMost M p) ∨
      (weighted = false ∧ (n:ℝ)/(2:ℝ)^m ≤ 2^M))
    (hf : ∀ (ω : AcceptedWord P) c, 0 ≤ ∑ i, ShiftRows.weights (V₀).H ω i *
      ((X c).read.value (TurnRead.pick P V₀ k hε hε' (ω,i)) : ℝ)) :
    Covers (fun z => (P.addr z).index) μ p (ε : ℝ) (jointHull P)
      (Grammar.emit X Y₀ K₀).region := by
  let a := fun x : AcceptedWord P => fun z => (Scale.ranks P V₀ x.val).r (P.addr z).cut
  let g := RankData.level P (Scale.levels P V₀)
  let L := packetLayout P V₀ hε hε' μ hμ weighted hn m M
  have hc : AnchorCase (heights P V₀ μ hμ weighted) μ p m M :=
    .inl ⟨rfl,hcase.imp (fun t => ⟨congrArg EndpointMode.ordinary t.1,t.2⟩)
      (fun t => ⟨congrArg EndpointMode.ordinary t.1,t.2⟩)⟩
  have ho := (common_approx P V₀ hε hε' μ hμ weighted hn m M a g hμ' hs hM hc hm).2
  have hn₀ := Program.augmented_nonneg P L a g _
    (Direct.supplement_nonneg m M P V₀ μ hμ weighted)
  have heq : (Grammar.emit X Y₀ K₀).region =
      Gram.region (Grammar.entries (K := K₀) id X Grammar.project)
        (Grammar.values Y₀ Grammar.project) := by
    ext ⟨e,v⟩
    exact (Grammar.program_correct (V := V₀) X Y₀ K₀ e v).symm
  rw [heq]
  refine Gram.transfer_inside _ _ P p _ T₀ hμ' hn₀ ho ?_
  intro ω
  apply Grammar.picked_scores (V := V₀) X Y₀ hk hε hε' ω (hf ω)
  intro z
  unfold Direct.projection average
  refine sum_congr rfl fun i _ => congrArg (ShiftRows.weights (V₀).H ω i * ·) ?_
  have hi := (TurnRead.exact P V₀ k hε hε' ω.property i).choose_spec
  exact score_value d ε q hn he he' hμ weighted m M z (shifted P V₀ (ω,i))
    hi.1 hi.2.2 ((show m ≤ K₀ by unfold Full.cap; omega).trans hk) hk

end
end IntervalSums.TurnRead.Physical.Build.Closed
