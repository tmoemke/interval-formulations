/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.DownPresenceTrace
public import IntervalSums.GramGeoDownPresenceEdge

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Identical inherited traces in different child contexts
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
open Classical Signed.Gram Decorated Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option quotPrecheck false

variable {n m k M : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    [DecidableEq (Choice P V k)] (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : EndpointMode) (hn : 0 < n) (α : I → ℝ)
    (v v' t : Choice P V k) (w w' a : Key n m M)
    (ω ω' : Legal (TurnRead.base P V k))
    (z : (watch P V μ hμ weighted hn α v w).Transcript)
    (z' : (watch P V μ hμ weighted hn α v' w').Transcript)
    (b : (watch P V μ hμ weighted hn α t a).Transcript)

theorem same_scope (hs : src t = src v) (s : Fin 16 × Route m)
    (he : Placement.enabled w.1 s) (hf : Placement.enabled a.1 s) :
    HEq ((watch P V μ hμ weighted hn α v w).scope ⟨s,he⟩)
      ((watch P V μ hμ weighted hn α t a).scope ⟨s,hf⟩) := by
  change HEq (Placement.scopeAt id (src v).1.level.val
    ((src v).2.getD (Turns.memory k 0)) _ _ he.1) (Placement.scopeAt id (src t).1.level.val
    ((src t).2.getD (Turns.memory k 0)) _ _ hf.1)
  rw [hs]

variable (hz : ((installed (k := k) (m := m) (M := M) P V μ hμ weighted hn α).catalogue.view
      ((fun ω : Legal (TurnRead.base P V k) => ω.val)) v w z).mass ω ≠ 0)
    (hz' : ((installed (k := k) (m := m) (M := M) P V μ hμ weighted hn α).catalogue.view
      ((fun ω : Legal (TurnRead.base P V k) => ω.val)) v' w' z').mass ω ≠ 0)
    (hb : ((installed (k := k) (m := m) (M := M) P V μ hμ weighted hn α).catalogue.view
      ((fun ω : Legal (TurnRead.base P V k) => ω.val)) t a b).mass ω' ≠ 0)
    (hb' : ((installed (k := k) (m := m) (M := M) P V μ hμ weighted hn α).catalogue.view
      ((fun ω : Legal (TurnRead.base P V k) => ω.val)) v' w' z').mass ω' ≠ 0)

include hz hz' hb hb' in
theorem down_contexts (hs : src t = src v) (label : (src v).2 ≠ none)
    (child : (kids v').Has (src v)) (seed : w.2 = w'.2) (seed' : a.2 = w'.2) :
    Cuts.DownAgree (placement P V v μ hμ weighted hn m) w
      (placement P V t μ hμ weighted hn m) a ∧
    ∀ s, Cuts.inherited s → ∀ (he : Placement.enabled w.1 s) (hf : Placement.enabled a.1 s),
      HEq (z ⟨s,he⟩) (b ⟨s,hf⟩) := by
  constructor
  · obtain ⟨⟨hc,hw⟩,_⟩ := (present_iff P V μ hμ weighted hn α v w z ω).mp hz
    obtain ⟨⟨hp,hw'⟩,_⟩ := (present_iff P V μ hμ weighted hn α v' w' z' ω).mp hz'
    obtain ⟨⟨ht,ha⟩,_⟩ := (present_iff P V μ hμ weighted hn α t a b ω').mp hb
    obtain ⟨⟨hp',ha'⟩,_⟩ := (present_iff P V μ hμ weighted hn α v' w' z' ω').mp hb'
    exact down_agree P V μ hμ weighted hn v v' t w w' a ω ω' hs label child
      hc hp ht hp' hw ha hw' ha'
  · intro s h he hf
    have hu := down_edge P V μ hμ weighted hn α v v' w w' ω z z'
      hz hz' child seed ⟨s,he⟩ h
    have ht := down_edge P V μ hμ weighted hn α t v' a w' ω' b z'
      hb hb' (by rw [hs]; exact child) seed' ⟨s,hf⟩ h
    exact Watch.readAt_heq (same_scope P V μ hμ weighted hn α v t w a hs s he hf) hu ht

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
