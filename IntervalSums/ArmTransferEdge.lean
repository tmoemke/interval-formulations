/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ArmTransferWatch
public import IntervalSums.DownTransferEdge
public import IntervalSums.SourceSwitch

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reading the two arms on installed grammar edges

Each enabled arm below the meeting has a deterministic supplying
slot at its parent. At the meeting the supplying slot lies on the
other arm. At the source it is the depth-zero descending copy.
All three operations preserve both forecasts and verification traces.
-/
namespace IntervalSums
open Classical Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H m u u' P L e e' : ℕ} {C C' : Cuts} {Ω I B Y Y' : Type}

namespace Upper.NamedKey.PatternRoles.Watch

/-- Full observations of a common point with the same policy determine
each other, regardless of the two trace alphabets. -/
theorem transfer_full (D : Watch m e P Ω Y) (D' : Watch m e' P Ω Y')
    {ω : Ω} (y : Y) (y' : Y') (s : Fin e' × Route m)
    (hs : D'.slot y' = s) (hk : (D'.slot y').2.1 = (D.slot y).2.1)
    (hu : (D.scope y).K = Finset.univ) (hu' : (D'.scope y').K = Finset.univ)
    (he : HEq ((D'.data y').point ω) ((D.data y).point ω)) (hp : D'.policy y' = D.policy y) :
    D.forecastAt (D.slot y) (D.slot y).2.1 (D.actual ω) =
      D'.forecastAt s (D.slot y).2.1 (D'.actual ω) ∧
    D'.readAt D s y (D'.actual ω) = some (D.actual ω y) := by
  have full {k k' : Fin (Full.cap m)} (h : k = k') (a : Origin.Scope k)
      (b : Origin.Scope k') (ha : a.K = Finset.univ) : Point.smaller h a b := by
    subst k'
    change b.K ⊆ a.K
    rw [ha]
    exact Finset.subset_univ _
  exact ⟨(D.forecastAt_actual _ _ (D.data y) (D.policy y) ω y rfl rfl hu
      (HEq.refl _) rfl).trans
      (D'.forecastAt_actual _ _ (D.data y) (D.policy y) ω y' hs hk hu' he hp).symm,
    D'.readAt_actual D s y y' hs hk (full hk _ _ hu') he hp⟩

end Upper.NamedKey.PatternRoles.Watch

namespace RankData.Cuts

def beforeMeeting (s : Fin 16 × Route m) : Prop :=
  match s.2.2 with
  | .inl t => t.val < s.2.1.val
  | .inr _ => False

def atMeeting (s : Fin 16 × Route m) : Prop :=
  match s.2.2 with
  | .inl t => t.val = s.2.1.val
  | .inr _ => False

variable (node : Ω → Option (Realized n H m u C))
    (node' : Ω → Option (Realized n H m u' C'))
    [Fintype I] (d : Heights n I H) (hn : 0 < n) {ω : Ω}
    (r : Realized n H m u C) (r' : Realized n H m u' C')
    (hr : node ω = some r) (hr' : node' ω = some r')
    (w w' : Context n m P (ExpandedPositions.width 16 m))
    (hw : w.1 = (placement node d hn).choose P ω)
    (hw' : w'.1 = (placement node' d hn).choose P ω)
    (seed : w.2 = w'.2) (α : I → ℝ) (turn : B → Fin (2^L)) (c c' : B)

include hr hw

include hr' hw' seed in
theorem arm_all (hX : r'.X = r.X) (hu : u' = u+1) (hx : r'.x = r.x/2)
    (y : {s // Placement.enabled w.1 s}) (hy : beforeMeeting y.val) :
    let D := monitor (placement node d hn) w d u α turn c
    let D' := monitor (placement node' d hn) w' d u' α turn c'
    Placement.enabled w'.1 (upSlot y.val) ∧
    D.forecastAt y.val y.val.2.1 (D.actual ω) =
      D'.forecastAt (upSlot y.val) y.val.2.1 (D'.actual ω) ∧
    D'.readAt D (upSlot y.val) y (D'.actual ω) = some (D.actual ω y) := by
  intro D D'
  obtain ⟨s,hs⟩ := y
  obtain ⟨z,hz⟩ := enabled_path node d hn r hr w hw s hs
  subst s
  cases z with
  | inr _ => exact False.elim hy
  | inl a =>
    let b := a.up hX hu hx hy
    let y := armRead node d hn r hr w hw a
    let y' := armRead node' d hn r' hr' w' hw' b
    have h := a.same_up hX hu hx hy
    have he := arm_up_slot a hX hu hx hy
    exact ⟨he.symm ▸ y'.property,
      D.transfer_full D' y y' _ he.symm rfl rfl rfl
        (arm_points node node' d hn r r' hr hr' w w' hw hw' h seed).symm
        (arm_policies node node' d hn r r' hr hr' w w' hw hw' h α).symm⟩

theorem meeting_all (y : {s // Placement.enabled w.1 s}) (hy : atMeeting y.val) :
    let D := monitor (placement node d hn) w d u α turn c
    Placement.enabled w.1 (otherSlot y.val) ∧
    D.forecastAt y.val y.val.2.1 (D.actual ω) =
      D.forecastAt (otherSlot y.val) y.val.2.1 (D.actual ω) ∧
    D.readAt D (otherSlot y.val) y (D.actual ω) = some (D.actual ω y) := by
  intro D
  obtain ⟨s,hs⟩ := y
  obtain ⟨z,hz⟩ := enabled_path node d hn r hr w hw s hs
  subst s
  cases z with
  | inr _ => exact False.elim hy
  | inl a =>
    let y := armRead node d hn r hr w hw a
    let y' := armRead node d hn r hr w hw (a.other hy)
    have h := a.same_other hy
    have he := arm_other_slot a hy
    exact ⟨he.symm ▸ y'.property,
      D.transfer_full D y y' _ he.symm rfl rfl rfl
        (arm_points node node d hn r r hr hr w w hw hw h rfl).symm
        (arm_policies node node d hn r r hr hr w w hw hw h α).symm⟩

theorem switch_all (k : Fin (Full.cap m)) (side : Bool)
    (hy : Placement.enabled w.1 (switchUpSlot k side)) :
    let D := monitor (placement node d hn) w d u α turn c
    let y := (⟨switchUpSlot k side,hy⟩ : {s // Placement.enabled w.1 s})
    Placement.enabled w.1 (switchDownSlot k side) ∧
    D.forecastAt y.val k (D.actual ω) =
      D.forecastAt (switchDownSlot k side) k (D.actual ω) ∧
    D.readAt D (switchDownSlot k side) y (D.actual ω) = some (D.actual ω y) := by
  obtain ⟨z,hz⟩ := enabled_path node d hn r hr w hw _ hy
  cases z with
  | inr v =>
    have he : some v.level = none := congrArg (fun s : Fin 16 × Route m => Route.level s.2) hz
    contradiction
  | inl a =>
    have hk : a.k = k := congrArg (fun s => s.2.1) hz
    have hrb : (a.right,a.sourceRight) = (side,side) :=
      Arm.colors.injective (colors.injective (congrArg Prod.fst hz))
    have ht : a.t = 0 := congrArg (fun s : Fin 16 × Route m => Sum.elim Fin.val Fin.val s.2.2) hz
    have hb : a.sourceRight = side := congrArg Prod.snd hrb
    have hs : a.right = a.sourceRight := (congrArg Prod.fst hrb).trans hb.symm
    subst k side
    intro D y
    have h := (switch_enabled node d hn r hr w hw a ht hs).2
    let y' : {s // Placement.enabled w.1 s} := ⟨_,h⟩
    exact ⟨h,D.transfer_full D y y' _ rfl rfl rfl (switchDownSlot_full _ _ turn u c)
      (heq_of_eq (switch_point node d hn r hr w hw a ht hs).symm)
      (switch_policy node d hn r hr w hw α a ht hs).symm⟩

end RankData.Cuts
end
end IntervalSums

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
    (v v' : Choice P V k) (w w' : Key n m M)
    (ω : AcceptedWord P × Fin (2^V.H))

variable (raw : Choice P V k → Key n m M → Fin 16 →
    Raw n m M (ExpandedPositions.width 16 m) (AcceptedWord P × Fin (2^V.H)))
    (z : (watch P V hε hε' μ hμ weighted hn α v w).Transcript)
    (z' : (watch P V hε hε' μ hμ weighted hn α v' w').Transcript)
    (hz : ((installed P V hε hε' μ hμ weighted hn α raw).catalogue.view
      (pick P V k hε hε') v w z).mass ω ≠ 0)
    (hz' : ((installed P V hε hε' μ hμ weighted hn α raw).catalogue.view
      (pick P V k hε hε') v' w' z').mass ω ≠ 0)

include hz hz' in
theorem arm_edge (child : (kids v').Has (src v)) (seed : w.2 = w'.2)
    (y : {s // Placement.enabled w.1 s}) (hy : Cuts.beforeMeeting y.val) :
    let D := watch P V hε hε' μ hμ weighted hn α v w
    let D' := watch P V hε hε' μ hμ weighted hn α v' w'
    Placement.enabled w'.1 (Cuts.upSlot y.val) ∧
    D.forecastAt y.val y.val.2.1 z = D'.forecastAt (Cuts.upSlot y.val) y.val.2.1 z' ∧
    D'.readAt D (Cuts.upSlot y.val) y z' = some (z y) := by
  obtain ⟨⟨_,hw⟩,ht⟩ := (present_iff P V hε hε' μ hμ weighted hn α v w raw z ω).mp hz
  obtain ⟨⟨hc',hw'⟩,ht'⟩ := (present_iff P V hε hε' μ hμ weighted hn α v' w' raw z' ω).mp hz'
  have hv := here_of_slot P V hε hε' μ hμ weighted hn v w ω hw y
  have ha := (TurnRead.exact P V k hε hε' ω.1.property ω.2).choose_spec
  obtain ⟨hl',hu,hl,hh⟩ := (Schedule.occupied (carries k) ha.1.2 hc' child).1 hv.2
  have hv' : here P V hε hε' v' ω := ⟨hc',hl'⟩
  obtain ⟨r,hr,hX⟩ := selected P V hε hε' v ω m hv
  obtain ⟨r',hr',hX'⟩ := selected P V hε hε' v' ω m hv'
  have h := hX'.trans hX.symm
  have hx := r.parent r' h hu hl (Nat.succ_le_succ hh)
  rw [ht,ht']
  exact Cuts.arm_all (fun x => node P V hε hε' v x m) (fun x => node P V hε hε' v' x m)
    (heights P V μ hμ weighted) hn r r' hr hr' w w' hw hw' seed α id
    ((src v).2.getD (Turns.memory k 0)) ((src v').2.getD (Turns.memory k 0)) h hu hx y hy

include hz in
theorem arm_meeting (y : {s // Placement.enabled w.1 s}) (hy : Cuts.atMeeting y.val) :
    let D := watch P V hε hε' μ hμ weighted hn α v w
    Placement.enabled w.1 (Cuts.otherSlot y.val) ∧
    D.forecastAt y.val y.val.2.1 z = D.forecastAt (Cuts.otherSlot y.val) y.val.2.1 z ∧
    D.readAt D (Cuts.otherSlot y.val) y z = some (z y) := by
  obtain ⟨⟨_,hw⟩,ht⟩ := (present_iff P V hε hε' μ hμ weighted hn α v w raw z ω).mp hz
  have hv := here_of_slot P V hε hε' μ hμ weighted hn v w ω hw y
  obtain ⟨r,hr,_⟩ := selected P V hε hε' v ω m hv
  rw [ht]
  exact Cuts.meeting_all (fun x => node P V hε hε' v x m) (heights P V μ hμ weighted)
    hn r hr w hw α id ((src v).2.getD (Turns.memory k 0)) y hy

include hz in
theorem arm_switch (j : Fin (Full.cap m)) (side : Bool)
    (hy : Placement.enabled w.1 (Cuts.switchUpSlot j side)) :
    let D := watch P V hε hε' μ hμ weighted hn α v w
    let y := (⟨Cuts.switchUpSlot j side,hy⟩ : {s // Placement.enabled w.1 s})
    Placement.enabled w.1 (Cuts.switchDownSlot j side) ∧
    D.forecastAt y.val j z = D.forecastAt (Cuts.switchDownSlot j side) j z ∧
    D.readAt D (Cuts.switchDownSlot j side) y z = some (z y) := by
  obtain ⟨⟨_,hw⟩,ht⟩ := (present_iff P V hε hε' μ hμ weighted hn α v w raw z ω).mp hz
  have hv := here_of_slot P V hε hε' μ hμ weighted hn v w ω hw ⟨_,hy⟩
  obtain ⟨r,hr,_⟩ := selected P V hε hε' v ω m hv
  rw [ht]
  exact Cuts.switch_all (fun x => node P V hε hε' v x m) (heights P V μ hμ weighted)
    hn r hr w hw α id ((src v).2.getD (Turns.memory k 0)) j side hy

end
end IntervalSums.TurnRead.Physical
