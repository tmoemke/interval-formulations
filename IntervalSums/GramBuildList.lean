/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramBuildCommon
public import IntervalSums.PortAddress

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Equality of source and child list marginals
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
    (weighted : EndpointMode) (hn : 0 < n)

open Flow.System
variable [Fintype Z] (weight : Z → ℝ) (α : I → ℝ)
    (hk : m + Full.cap m ≤ k) (v : Choice P V k) (w : Key n m M)
local notation "sched" => localSchedule P V μ hμ weighted hn weight
local notation "marks" => reservedCode P V μ hμ weighted hn α
local notation "trees" => (fun ω : Legal (TurnRead.base P V k) => ω.val)
local notation "edgeOf" => listEdge P V μ hμ weighted hn weight α

def portList (ω : Legal (TurnRead.base P V k)) (i : Port) (u : NodeState P V k)
    (r : Reserved (distances P V m v) (level P V v)) :=
  let g := (sched v w).group (src v) r.val
  Envelope.law (common_le (distances P V m v) (level P V v) r.val)
    (Nat.le_of_lt_succ r.val.2.2.isLt) (port_depth_le i r.val)
    (decide (0 < g.total u.1.lo.val (u.1.hi.val+1)))
    (g.law u.1.lo.val (u.1.hi.val+1)) (marks v w r ω)

local notation "onPort" => portList P V μ hμ weighted hn weight α

theorem portList_avg (vp : Picked P V k v) (ω : Legal (TurnRead.base P V k))
    (hv : 0 < (trees ω).count v)
    (hw : w.1 = (placement P V v μ hμ weighted hn m).choose M ω)
    (i : Port) (u : NodeState P V k) (hi : (TurnRead.base P V k).port v i = some u)
    (j : IncomingAt m id u) (f : Envelope m (Option Z) → ℝ) :
    (onPort v w ω i u (pickPort P V k hk vp i hi j)).avg f =
      (edgeOf ω w.2 u j).avg f := by
  by_cases ho : i = .source
  · subst i
    have hu : src v = u := Option.some.inj hi
    subst u
    rw [listEdge_at P V μ hμ weighted hn weight α v w ω hv hw]
    rfl
  obtain ⟨t,⟨ht,hs⟩,_⟩ := port_unique P V k ω hv hi
  subst u
  let a : Key n m M := ((placement P V t μ hμ weighted hn m).choose M ω,w.2)
  have he := listEdge_at P V μ hμ weighted hn weight α t a ω ht rfl j
  refine Eq.trans ?_ (congrArg (fun l => l.avg f) he.symm)
  have hp := pickPort_match P V k hk vp i hi j
  have hc := outgoing_kid hi ho
  have hv' : labelled P V v ω := ⟨hv,hp.source⟩
  have ht' : labelled P V t ω := ⟨ht,j.property.1⟩
  have hg := (certified_edge P V μ hμ weighted hn t v a w ω ht' hv' hc rfl hw
    hk weight α j.val).1
  let r := pickPort P V k hk vp i hi j
  have hr : r.val = parent j.val := by
    change portRole i j.val = _
    cases i <;> first | rfl | contradiction
  have eg : (sched v w).group (src v) r.val = (sched t a).group (src t) j.val.val := by
    rw [hr]
    exact hg
  have ed : r.val.1.val + portStep i = j.val.val.1.val := hp.depth
  unfold portList sourceList
  dsimp only
  rw [eg]
  refine Envelope.congr hp.exponent (congrArg Fin.val hp.band) ed rfl (fun _ => rfl) ?_ f
  intro h
  have live := ((sched t a).live_iff (src t) j.val.val).mpr
    ⟨j.property.2,j.property.1,of_decide_eq_true h⟩
  exact reservedCode_outgoing P V μ hμ weighted hn t v a w ω ht' hv' hc rfl hw hk
    weight α rfl vp i hi ho j live

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
