/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ReservedCode
public import IntervalSums.ReservedDraw
public import IntervalSums.VerificationNote

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Common laws for the lists at a shifted state

The state determines which incoming roles exist. Its sheet records
their envelopes at their linked coordinates and pads every other
coordinate with `none`. At a given sample the unique occupied tuple
with this source supplies the address law and its physical header.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

abbrev Sheet (m : ℕ) (Z : Type) := Linked m → Envelope m (Option Z)

variable {n m k M : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε) [Fintype Z]

section Format
variable (m k : ℕ)

def format : EdgeFormat (NodeState P V k) (Sheet m Z) where
  I := IncomingAt m id
  finite _ := inferInstance
  eq _ := inferInstance
  X _ _ := Envelope m (Option Z)
  values _ _ := inferInstance
  encode u x j := if h : u.2 ≠ none ∧ Active (distancesAt m id u) u.1.level.val j.val
    then x ⟨j,h⟩ else none

theorem format_at (u : NodeState P V k) (x : IncomingAt m id u → Envelope m (Option Z))
    (j : IncomingAt m id u) : (format P V m k).encode u x j.val = x j :=
  dif_pos j.property

theorem format_absent (u : NodeState P V k) (x : IncomingAt m id u → Envelope m (Option Z))
    (j : Linked m) (hj : ¬ (u.2 ≠ none ∧ Active (distancesAt m id u) u.1.level.val j.val)) :
    (format P V m k).encode u x j = none :=
  dif_neg hj

theorem format_injective (u : NodeState P V k) :
    Function.Injective ((format P V m k).encode u) := by
  intro x y he
  funext j
  exact (format_at P V m k u x j).symm.trans
    ((congrFun he j.val).trans (format_at P V m k u y j))

end Format

variable (hε : 0 < ε) (hε' : ε ≤ 1) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : EndpointMode) (hn : 0 < n) (weight : Z → ℝ) (α : I → ℝ)
    (v : Choice P V k) (w : Key n m M) (ω : Samples P V)

/-- The gate depends on the total weight of the group on this interval.
A zero total always gives the empty envelope. -/
def sourceList (j : IncomingAt m id (src v)) : Law (Envelope m (Option Z)) :=
  let s := localSchedule P V hε hε' μ hμ weighted hn weight v w
  Envelope.law (common_le (distances P V m v) (level P V v) j.val.val)
    (Nat.le_of_lt_succ j.val.val.2.2.isLt) j.val.val.1.isLt.le
    (decide (0 < s.total (src v) j.val.val)) (s.address (src v) j.val.val)
    (reservedCode P V hε hε' μ hμ weighted hn α v w ⟨j.val.val,j.property.2⟩ ω)

theorem sourceList_normal (j : IncomingAt m id (src v)) :
    (sourceList P V hε hε' μ hμ weighted hn weight α v w ω j).Normal := by
  let s := localSchedule P V hε hε' μ hμ weighted hn weight v w
  exact Envelope.normal _ _ _ _ _ _ ((s.group (src v) j.val.val).law_normal _ _)

theorem sourceList_empty (j : IncomingAt m id (src v))
    (hj : ¬ (localSchedule P V hε hε' μ hμ weighted hn weight v w).live (src v) j.val.val) :
    sourceList P V hε hε' μ hμ weighted hn weight α v w ω j = Law.pure none := by
  let s := localSchedule P V hε hε' μ hμ weighted hn weight v w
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
  if h : ∃ t, 0 < (pick P V k hε hε' ω).count t ∧ src t = u then
    sourceList P V hε hε' μ hμ weighted hn weight α h.choose
      ((placement P V hε hε' h.choose μ hμ weighted hn m).choose M ω,b) ω
      ⟨j.val,by rw [h.choose_spec.2]; exact j.property⟩
  else Law.pure none

theorem listEdge_normal (j : IncomingAt m id u) :
    (listEdge P V hε hε' μ hμ weighted hn weight α ω b u j).Normal := by
  unfold listEdge
  split
  · exact sourceList_normal ..
  · simp [Law.Normal]

theorem listEdge_at (hv : 0 < (pick P V k hε hε' ω).count v)
    (hw : w.1 = (placement P V hε hε' v μ hμ weighted hn m).choose M ω)
    (j : IncomingAt m id (src v)) :
    listEdge P V hε hε' μ hμ weighted hn weight α ω w.2 (src v) j =
      sourceList P V hε hε' μ hμ weighted hn weight α v w ω j := by
  have h : ∃ t, 0 < (pick P V k hε hε' ω).count t ∧ src t = src v := ⟨v,hv,rfl⟩
  have he : h.choose = v :=
    TurnRead.source_unique P V k hε hε' ω h.choose_spec.1 hv h.choose_spec.2
  have aux (t : Choice P V k) (ht : t = v) (l : IncomingAt m id (src t)) (hl : l.val = j.val) :
      sourceList P V hε hε' μ hμ weighted hn weight α t
        ((placement P V hε hε' t μ hμ weighted hn m).choose M ω,w.2) ω l =
      sourceList P V hε hε' μ hμ weighted hn weight α v w ω j := by
    subst t
    rw [← hw,show l = j from Subtype.ext hl]
  rw [listEdge,dif_pos h]
  exact aux h.choose he _ rfl

end
end IntervalSums.TurnRead.Physical
