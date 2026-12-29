/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ArmPresenceEdge

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Identical child arm traces for a shared upstream transcript

For each slot strictly below a meeting, the same parent transcript
recovers the child's entire trace in either local alphabet.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Decorated Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m k M : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (hε : 0 < ε) (hε' : ε ≤ 1) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : EndpointMode) (hn : 0 < n) (α : I → ℝ)
    (v v' t : Choice P V k) (w w' a : Key n m M)
    (ω ω' : AcceptedWord P × Fin (2^V.H))
    (raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (AcceptedWord P × Fin (2^V.H)))
    (z : (watch P V hε hε' μ hμ weighted hn α v w).Transcript)
    (z' : (watch P V hε hε' μ hμ weighted hn α v' w').Transcript)
    (b : (watch P V hε hε' μ hμ weighted hn α t a).Transcript)

variable (hz : ((installed P V hε hε' μ hμ weighted hn α raw).catalogue.view
      (pick P V k hε hε') v w z).mass ω ≠ 0)
    (hz' : ((installed P V hε hε' μ hμ weighted hn α raw).catalogue.view
      (pick P V k hε hε') v' w' z').mass ω ≠ 0)
    (hb : ((installed P V hε hε' μ hμ weighted hn α raw).catalogue.view
      (pick P V k hε hε') t a b).mass ω' ≠ 0)
    (hb' : ((installed P V hε hε' μ hμ weighted hn α raw).catalogue.view
      (pick P V k hε hε') v' w' z').mass ω' ≠ 0)

include hz hz' hb hb' in
theorem arm_contexts (hk : m + Full.cap m ≤ k) (hs : src t = src v) (label : (src v).2 ≠ none)
    (child : (kids v').Has (src v)) (seed : w.2 = w'.2) (seed' : a.2 = w'.2) :
    Cuts.ArmAgree (placement P V hε hε' v μ hμ weighted hn m) w
      (placement P V hε hε' t μ hμ weighted hn m) a ∧
    ∀ s, Cuts.beforeMeeting s → ∀ (he : Placement.enabled w.1 s) (hf : Placement.enabled a.1 s),
      HEq (z ⟨s,he⟩) (b ⟨s,hf⟩) := by
  constructor
  · obtain ⟨⟨hc,hw⟩,_⟩ := (present_iff P V hε hε' μ hμ weighted hn α v w raw z ω).mp hz
    obtain ⟨⟨hp,hw'⟩,_⟩ := (present_iff P V hε hε' μ hμ weighted hn α v' w' raw z' ω).mp hz'
    obtain ⟨⟨ht,ha⟩,_⟩ := (present_iff P V hε hε' μ hμ weighted hn α t a raw b ω').mp hb
    obtain ⟨⟨hp',ha'⟩,_⟩ := (present_iff P V hε hε' μ hμ weighted hn α v' w' raw z' ω').mp hb'
    exact arm_agree P V hε hε' μ hμ weighted hn v v' t w w' a ω ω' (by unfold Full.cap at hk; omega) hs label child
      hc hp ht hp' hw ha hw' ha'
  · intro s h he hf
    have hu := arm_edge P V hε hε' μ hμ weighted hn α v v' w w' ω raw z z'
      hz hz' child seed ⟨s,he⟩ h
    have ht := arm_edge P V hε hε' μ hμ weighted hn α t v' a w' ω' raw b z'
      hb hb' (by rw [hs]; exact child) seed' ⟨s,hf⟩ h
    exact Watch.readAt_heq (same_scope P V hε hε' μ hμ weighted hn α v t w a hs s he hf) hu.2.2 ht.2.2

end
end IntervalSums.TurnRead.Physical
