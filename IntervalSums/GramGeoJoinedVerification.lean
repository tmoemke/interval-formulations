/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.JoinedVerification
public import IntervalSums.GramGeoInheritedNotes

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Verification transfers at a join of different samples
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
open Classical Signed.Gram Decorated Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 360000
set_option quotPrecheck false

variable {n m k M : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    [DecidableEq (Choice P V k)] (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : EndpointMode) (hn : 0 < n) (α : I → ℝ)
    (b : PhysicalSeeds m M)

local notation "cat" => Installation.catalogue (installed (k := k) (m := m) (M := M) P V μ hμ weighted hn α)
local notation "trees" => (fun ω : Legal (TurnRead.base P V k) => ω.val)
local notation "monitorAt" => watch P V μ hμ weighted hn α
local notation "siteAt" => (fun v : Choice P V k => placement P V v μ hμ weighted hn m)
local notation "positive" => at_pick P V μ hμ weighted hn α b
local notation "tags" => obs P V (cat) b

/-- Forecast equality is inherited as a separate observation. This
avoids inferring equality of subdivision headers from equality of traces. -/
def AgreeForecast (v : Choice P V k) (j : (cat).Key v b) (w : Choice P V k) (l : (cat).Key w b) :=
  ∀ s, Cuts.beforeMeeting s →
    (Placement.enabled j.1 s ↔ Placement.enabled l.1 s) ∧
    (Placement.enabled j.1 s →
      (monitorAt v (j.1,b)).forecastAt s s.2.1 j.2 =
        (monitorAt w (l.1,b)).forecastAt s s.2.1 l.2)

local notation "sameForecast" => AgreeForecast P V μ hμ weighted hn α b

theorem forecast_parent_note (hk : m + Full.cap m ≤ k) (u : NodeState P V k) (hl : u.2 ≠ none) :
    fromParent P V (cat) b (sameForecast) u := by
  intro p hchild x y hx hy he v w hv sv hw sw s hs
  have ha := (arm_parent_note P V μ hμ weighted hn α b hk u hl
    p hchild x y hx hy he v w hv sv hw sw s hs).1
  refine ⟨ha,fun h => ?_⟩
  let j := (cat).pick x v b
  let j' := (cat).pick x p b
  let l := (cat).pick y w b
  have hp := positive y p hy
  rw [← he] at hp
  have h₁ := arm_edge P V μ hμ weighted hn α v p (j.1,b) (j'.1,b)
    x j.2 j'.2 (positive x v hv) (positive x p hx) (by rwa [sv]) rfl ⟨s,h⟩ hs
  have h₂ := arm_edge P V μ hμ weighted hn α w p (l.1,b) (j'.1,b)
    y l.2 j'.2 (positive y w hw) hp (by rwa [sw]) rfl ⟨s,ha.mp h⟩ hs
  exact h₁.2.1.trans h₂.2.1.symm

theorem forecast_note (hk : m + Full.cap m ≤ k) (u : NodeState P V k) (hl : u.2 ≠ none)
    {x y : Legal (TurnRead.base P V k)} {v w : Choice P V k}
    (hv : 0 < (trees x).count v) (sv : src v = u)
    (hw : 0 < (trees y).count w) (sw : src w = u)
    (he : (tags).token u x = (tags).token u y) :
    sameForecast v ((cat).pick x v b) w ((cat).pick y w b) := by
  refine inherit_edge P V (cat) b (sameForecast)
    (fun _ _ _ _ => ⟨Iff.rfl,fun _ => rfl⟩) ?_ u
    (forecast_parent_note P V μ hμ weighted hn α b hk u hl) hv sv hw sw he
  intro v j w l t c h₁ h₂ s hs
  obtain ⟨he,hf⟩ := h₁ s hs
  obtain ⟨he',hf'⟩ := h₂ s hs
  exact ⟨he.trans he',fun h => (hf h).trans (hf' (he.mp h))⟩

variable {x y : Legal (TurnRead.base P V k)} {p v : Choice P V k}
    (hp : 0 < x.val.count p) (hv : 0 < y.val.count v)
    (child : (kids p).Has (src v)) (hl : (src v).2 ≠ none)
    (he : (obs P V (Installation.catalogue (installed (k := k) (m := m) (M := M) P V μ hμ weighted hn α)) b).token
      (src v) x =
      (obs P V (Installation.catalogue (installed (k := k) (m := m) (M := M) P V μ hμ weighted hn α)) b).token (src v) y)
    (s : Fin 16 × Route m)
    (hen : Placement.enabled
      ((Installation.catalogue (installed (k := k) (m := m) (M := M) P V μ hμ weighted hn α)).pick y v b).1 s)

include hp hv child hl he

/-- All positive-depth descending requests, including missing ones,
are determined by the parent side of the join. -/
theorem down_joined_presence :
    let j := (cat).pick y v b
    let l := (cat).pick x p b
    Cuts.DownPresence (siteAt v) (j.1,b) (siteAt p) (l.1,b) := by
  intro j l
  obtain ⟨t,ht,st⟩ := child_exists P V k x hp child
  let a := (cat).pick x t b
  have ha := down_note P V μ hμ weighted hn α b (src v) hl ht st hv rfl he
  obtain ⟨⟨_,hw⟩,_⟩ := (present_iff P V μ hμ weighted hn α t (a.1,b) a.2 x).mp
    (positive x t ht)
  obtain ⟨⟨_,hw'⟩,_⟩ := (present_iff P V μ hμ weighted hn α p (l.1,b) l.2 x).mp
    (positive x p hp)
  have g := down_presence P V μ hμ weighted hn t p (a.1,b) (l.1,b) x
    ⟨ht,by rwa [st]⟩ hp (by rwa [st]) hw hw'
  exact ⟨fun s hs => (ha _ (Cuts.continues_child hs).1).1.symm.trans (g.child s hs),
    fun s hs => (ha s hs).1.symm.trans (g.parent s hs),
    fun s hs => (ha s hs).2.1.symm.trans (g.cells s hs)⟩

/-- At every arm below the meeting the parent's slot and the child's
remembered turn still decide presence across different samples. -/
theorem arm_joined_presence (hk : m + Full.cap m ≤ k) :
    let j := (cat).pick y v b
    let l := (cat).pick x p b
    Cuts.ArmPresence (childBit P V v) (siteAt v) (j.1,b) (siteAt p) (l.1,b) := by
  intro j l
  obtain ⟨t,ht,st⟩ := child_exists P V k x hp child
  let a := (cat).pick x t b
  have ha := arm_note P V μ hμ weighted hn α b hk (src v) hl ht st hv rfl he
  obtain ⟨⟨_,hw⟩,_⟩ := (present_iff P V μ hμ weighted hn α t (a.1,b) a.2 x).mp
    (positive x t ht)
  obtain ⟨⟨_,hw'⟩,_⟩ := (present_iff P V μ hμ weighted hn α p (l.1,b) l.2 x).mp
    (positive x p hp)
  have g := arm_presence P V μ hμ weighted hn t p (a.1,b) (l.1,b) x
    (by unfold Full.cap at hk; omega) ⟨ht,by rwa [st]⟩ hp (by rwa [st]) hw hw'
  rw [show childBit P V t = childBit P V v by rw [childBit,childBit,st]] at g
  exact ⟨fun s hs => (ha s hs).1.symm.trans (g.parent s hs),
    fun s hs => (ha s hs).2.1.symm.trans (g.cells s hs)⟩

theorem down_joined (hs : Cuts.inherited s) :
    let j := (cat).pick y v b
    let l := (cat).pick x p b
    let D := monitorAt v (j.1,b)
    let D' := monitorAt p (l.1,b)
    Placement.enabled l.1 (Cuts.downParentSlot s) ∧
    Cuts.pathCells (siteAt v) (j.1,b) s =
      Cuts.pathCells (siteAt p) (l.1,b) (Cuts.downParentSlot s) ∧
    D'.readAt D (Cuts.downParentSlot s) ⟨s,hen⟩ l.2 =
      some ((show D.Transcript from j.2) ⟨s,hen⟩) := by
  intro j l D D'
  have hex := child_exists P V k x hp child
  let t := hex.choose
  have ht := hex.choose_spec.1
  have st := hex.choose_spec.2
  let a := (cat).pick x t b
  have hd := down_note P V μ hμ weighted hn α b
    (src v) hl ht st hv rfl he s hs
  have h : Placement.enabled a.1 s := hd.1.mpr hen
  have ch : (kids p).Has (src t) := by rwa [st]
  have h₁ := positive x t ht
  have h₂ := positive x p hp
  have g := down_joined_presence P V μ hμ weighted hn α b hp hv child hl he
  have hr := down_edge P V μ hμ weighted hn α t p (a.1,b) (l.1,b) x
    a.2 l.2 h₁ h₂ ch rfl ⟨s,h⟩ hs
  refine ⟨((g.parent s hs).mp hen).2,(g.cells s hs).trans (if_pos hen.1),?_⟩
  exact Watch.readAt_transfer (s := Cuts.downParentSlot s) (D := D') (D₁ := monitorAt t (a.1,b)) (D₂ := D)
    (i := ⟨s,h⟩) (j := ⟨s,hen⟩) (z := l.2)
    (x := (show (monitorAt t (a.1,b)).Transcript from a.2) ⟨s,h⟩)
    (y := (show D.Transcript from j.2) ⟨s,hen⟩) rfl
    (same_scope P V μ hμ weighted hn α t v (a.1,b) (j.1,b) st.symm s h hen)
    hr (hd.2.2 h hen)

theorem arm_joined (hk : m + Full.cap m ≤ k) (hs : Cuts.beforeMeeting s) :
    let j := (cat).pick y v b
    let l := (cat).pick x p b
    let D := monitorAt v (j.1,b)
    let D' := monitorAt p (l.1,b)
    Placement.enabled l.1 (Cuts.upSlot s) ∧
    Cuts.pathCells (siteAt v) (j.1,b) s =
      Cuts.pathCells (siteAt p) (l.1,b) (Cuts.upSlot s) ∧
    D.forecastAt s s.2.1 j.2 = D'.forecastAt (Cuts.upSlot s) s.2.1 l.2 ∧
    D'.readAt D (Cuts.upSlot s) ⟨s,hen⟩ l.2 =
      some ((show D.Transcript from j.2) ⟨s,hen⟩) := by
  intro j l D D'
  have hex := child_exists P V k x hp child
  let t := hex.choose
  have ht := hex.choose_spec.1
  have st := hex.choose_spec.2
  let a := (cat).pick x t b
  have hd := arm_note P V μ hμ weighted hn α b
    hk (src v) hl ht st hv rfl he s hs
  have hf := forecast_note P V μ hμ weighted hn α b
    hk (src v) hl ht st hv rfl he s hs
  have h : Placement.enabled a.1 s := hd.1.mpr hen
  have ch : (kids p).Has (src t) := by rwa [st]
  have h₁ := positive x t ht
  have h₂ := positive x p hp
  have g := arm_joined_presence P V μ hμ weighted hn α b hp hv child hl he hk
  have hr := arm_edge P V μ hμ weighted hn α t p (a.1,b) (l.1,b) x
    a.2 l.2 h₁ h₂ ch rfl ⟨s,h⟩ hs
  refine ⟨hr.1,(g.cells s hs).trans (if_pos ((g.parent s hs).mp hen).2),
    (hf.2 h).symm.trans hr.2.1,?_⟩
  exact Watch.readAt_transfer (s := Cuts.upSlot s) (D := D') (D₁ := monitorAt t (a.1,b)) (D₂ := D)
    (i := ⟨s,h⟩) (j := ⟨s,hen⟩) (z := l.2)
    (x := (show (monitorAt t (a.1,b)).Transcript from a.2) ⟨s,h⟩)
    (y := (show D.Transcript from j.2) ⟨s,hen⟩) rfl
    (same_scope P V μ hμ weighted hn α t v (a.1,b) (j.1,b) st.symm s h hen)
    hr.2.2 (hd.2.2 h hen)

end
end IntervalSums.TurnRead.Physical.Build.Closed.LegalPackets
