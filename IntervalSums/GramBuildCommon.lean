/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.CommonList
public import IntervalSums.GramBuildCode

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Common laws on incident states of a legal tree
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
open Classical Signed.Gram Decorated Flow Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
set_option quotPrecheck false

variable {n m k M : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε) [Fintype Z]

variable [DecidableEq (Choice P V k)] (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : EndpointMode) (hn : 0 < n) (weight : Z → ℝ) (α : I → ℝ)
    (v : Choice P V k) (w : Key n m M) (ω : Legal (TurnRead.base P V k))

/-- The gate depends on the total weight of the group on this interval.
A zero total always gives the empty envelope. -/
def sourceList (j : IncomingAt m id (src v)) : Law (Envelope m (Option Z)) :=
  let s := localSchedule P V μ hμ weighted hn weight v w
  Envelope.law (common_le (distances P V m v) (level P V v) j.val.val)
    (Nat.le_of_lt_succ j.val.val.2.2.isLt) j.val.val.1.isLt.le
    (decide (0 < s.total (src v) j.val.val)) (s.address (src v) j.val.val)
    (reservedCode P V μ hμ weighted hn α v w ⟨j.val.val,j.property.2⟩ ω)

theorem sourceList_normal (j : IncomingAt m id (src v)) :
    (sourceList P V μ hμ weighted hn weight α v w ω j).Normal := by
  let s := localSchedule P V μ hμ weighted hn weight v w
  exact Envelope.normal _ _ _ _ _ _ ((s.group (src v) j.val.val).law_normal _ _)

theorem sourceList_empty (j : IncomingAt m id (src v))
    (hj : ¬ (localSchedule P V μ hμ weighted hn weight v w).live (src v) j.val.val) :
    sourceList P V μ hμ weighted hn weight α v w ω j = Law.pure none := by
  let s := localSchedule P V μ hμ weighted hn weight v w
  have h : ¬ 0 < s.total (src v) j.val.val :=
    fun ht => hj ((s.live_iff (src v) j.val.val).mpr ⟨j.property.2,j.property.1,ht⟩)
  unfold sourceList
  dsimp only
  rw [decide_eq_false h]
  rfl

variable (b : PhysicalSeeds m M) (u : NodeState P V k)

/-- The common law at a state is independent of which incident port
will read it. States absent from the sample use the empty law. -/
def listEdge (j : IncomingAt m id u) : Law (Envelope m (Option Z)) :=
  if h : ∃ t, 0 < ω.val.count t ∧ src t = u then
    sourceList P V μ hμ weighted hn weight α h.choose
      ((placement P V h.choose μ hμ weighted hn m).choose M ω,b) ω
      ⟨j.val,by rw [h.choose_spec.2]; exact j.property⟩
  else Law.pure none

theorem listEdge_normal (j : IncomingAt m id u) :
    (listEdge P V μ hμ weighted hn weight α ω b u j).Normal := by
  unfold listEdge
  split
  · exact sourceList_normal ..
  · simp [Law.Normal]

theorem listEdge_at (hv : 0 < ω.val.count v)
    (hw : w.1 = (placement P V v μ hμ weighted hn m).choose M ω)
    (j : IncomingAt m id (src v)) :
    listEdge P V μ hμ weighted hn weight α ω w.2 (src v) j =
      sourceList P V μ hμ weighted hn weight α v w ω j := by
  have h : ∃ t, 0 < ω.val.count t ∧ src t = src v := ⟨v,hv,rfl⟩
  have he : h.choose = v :=
    source_unique P V k ω h.choose_spec.1 hv h.choose_spec.2
  have aux (t : Choice P V k) (ht : t = v) (l : IncomingAt m id (src t)) (hl : l.val = j.val) :
      sourceList P V μ hμ weighted hn weight α t
        ((placement P V t μ hμ weighted hn m).choose M ω,w.2) ω l =
      sourceList P V μ hμ weighted hn weight α v w ω j := by
    subst t
    rw [← hw,show l = j from Subtype.ext hl]
  rw [listEdge,dif_pos h]
  exact aux h.choose he _ rfl

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
