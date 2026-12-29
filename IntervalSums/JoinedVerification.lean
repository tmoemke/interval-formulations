/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.InheritedNotes

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Verification transfers at a join of different samples

The parent sample supplies a child occurrence at the joined state.
Its inherited entries agree with those of the selected child sample.
A successful restriction therefore reads directly into the selected
child alphabet, even if the remaining entries of the two headers differ.
-/
namespace IntervalSums.Upper.NamedKey.PatternRoles
open Classical GridFit ExpandedPositions
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {m P e : ℕ} {Ω Y Y₁ Y₂ : Type}

namespace Point

private theorem convert_transfer {A B C : Type} {a : A} {b : B} {c : C}
    (h : convert a = some b) (he : HEq b c) : convert a = some c := by
  apply convert_eq
  unfold convert at h
  split at h
  · rename_i hv
    cases h
    exact hv.choose_spec.trans he
  contradiction

theorem read_transfer {k k₁ k₂ : Fin (Full.cap m)} {A : Origin P Ω k}
    {B : Origin P Ω k₁} {C : Origin P Ω k₂}
    {hk : k = k₁} (hd : k₁ = k₂) {s : Origin.Scope k}
    {t : Origin.Scope k₁} {t' : Origin.Scope k₂}
    {ht : smaller hk s t} {z : A.Trace s} {x : B.Trace t} {y : C.Trace t'}
    (he : HEq t t') (hx : read A B hk s t ht z = some x) (hxy : HEq x y) :
    ∃ ht' : smaller (hk.trans hd) s t', read A C (hk.trans hd) s t' ht' z = some y := by
  subst k₁ k₂
  have he' := eq_of_heq he
  subst t'
  refine ⟨ht,?_⟩
  change (A.narrow s t ht z).bind convert = some x at hx
  change (A.narrow s t ht z).bind convert = some y
  cases h : A.narrow s t ht z with
  | none => rw [h] at hx; contradiction
  | some a =>
    rw [h,Option.bind_some] at hx
    exact convert_transfer hx hxy

end Point

namespace Watch

theorem readAt_transfer {D : Watch m e P Ω Y} {D₁ : Watch m e P Ω Y₁} {D₂ : Watch m e P Ω Y₂}
    {s : Fin e × Route m} {i : Y₁} {j : Y₂} {z : D.Transcript}
    {x : (D₁.data i).Trace (D₁.scope i)} {y : (D₂.data j).Trace (D₂.scope j)}
    (hd : (D₁.slot i).2.1 = (D₂.slot j).2.1) (he : HEq (D₁.scope i) (D₂.scope j))
    (hx : D.readAt D₁ s i z = some x) (hxy : HEq x y) :
    D.readAt D₂ s j z = some y := by
  unfold readAt at hx ⊢
  split at hx
  · rename_i hs
    rw [dif_pos hs]
    dsimp only at hx ⊢
    split at hx <;> try contradiction
    rename_i hk
    split at hx <;> try contradiction
    obtain ⟨ht',hy⟩ := Point.read_transfer (C := D₂.data j) hd he hx hxy
    rw [dif_pos (hk.trans hd),dif_pos ht']
    exact hy
  contradiction

end Watch
end
end IntervalSums.Upper.NamedKey.PatternRoles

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
    (raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (AcceptedWord P × Fin (2^V.H)))
    (b : PhysicalSeeds m M)

local notation "cat" => Installation.catalogue (installed P V hε hε' μ hμ weighted hn α raw)
local notation "trees" => pick P V k hε hε'
local notation "monitorAt" => watch P V hε hε' μ hμ weighted hn α
local notation "siteAt" => (fun v : Choice P V k => placement P V hε hε' v μ hμ weighted hn m)
local notation "positive" => at_pick P V hε hε' μ hμ weighted hn α raw b
local notation "tags" => obs P V hε hε' (cat) b

/-- Forecast equality is inherited as a separate observation. This
avoids inferring equality of subdivision headers from equality of traces. -/
def AgreeForecast (v : Choice P V k) (j : (cat).Key v b) (w : Choice P V k) (l : (cat).Key w b) :=
  ∀ s, Cuts.beforeMeeting s →
    (Placement.enabled j.1 s ↔ Placement.enabled l.1 s) ∧
    (Placement.enabled j.1 s →
      (monitorAt v (j.1,b)).forecastAt s s.2.1 j.2 =
        (monitorAt w (l.1,b)).forecastAt s s.2.1 l.2)

local notation "sameForecast" => AgreeForecast P V hε hε' μ hμ weighted hn α raw b

theorem forecast_parent_note (hk : m + Full.cap m ≤ k) (u : NodeState P V k) (hl : u.2 ≠ none) :
    fromParent P V hε hε' (cat) b (sameForecast) u := by
  intro p hchild x y hx hy he v w hv sv hw sw s hs
  have ha := (arm_parent_note P V hε hε' μ hμ weighted hn α raw b hk u hl
    p hchild x y hx hy he v w hv sv hw sw s hs).1
  refine ⟨ha,fun h => ?_⟩
  let j := (cat).pick x v b
  let j' := (cat).pick x p b
  let l := (cat).pick y w b
  have hp := positive y p hy
  rw [← he] at hp
  have h₁ := arm_edge P V hε hε' μ hμ weighted hn α v p (j.1,b) (j'.1,b)
    x raw j.2 j'.2 (positive x v hv) (positive x p hx) (by rwa [sv]) rfl ⟨s,h⟩ hs
  have h₂ := arm_edge P V hε hε' μ hμ weighted hn α w p (l.1,b) (j'.1,b)
    y raw l.2 j'.2 (positive y w hw) hp (by rwa [sw]) rfl ⟨s,ha.mp h⟩ hs
  exact h₁.2.1.trans h₂.2.1.symm

theorem forecast_note (hk : m + Full.cap m ≤ k) (u : NodeState P V k) (hl : u.2 ≠ none)
    {x y : Samples P V} {v w : Choice P V k}
    (hv : 0 < (trees x).count v) (sv : src v = u)
    (hw : 0 < (trees y).count w) (sw : src w = u)
    (he : (tags).token u x = (tags).token u y) :
    sameForecast v ((cat).pick x v b) w ((cat).pick y w b) := by
  refine inherit_edge P V hε hε' (cat) b (sameForecast)
    (fun _ _ _ _ => ⟨Iff.rfl,fun _ => rfl⟩) ?_ u
    (forecast_parent_note P V hε hε' μ hμ weighted hn α raw b hk u hl) hv sv hw sw he
  intro v j w l t c h₁ h₂ s hs
  obtain ⟨he,hf⟩ := h₁ s hs
  obtain ⟨he',hf'⟩ := h₂ s hs
  exact ⟨he.trans he',fun h => (hf h).trans (hf' (he.mp h))⟩

variable {x y : Samples P V} {p v : Choice P V k}
    (hp : 0 < (pick P V k hε hε' x).count p) (hv : 0 < (pick P V k hε hε' y).count v)
    (child : (kids p).Has (src v)) (hl : (src v).2 ≠ none)
    (he : (obs P V hε hε' (Installation.catalogue (installed P V hε hε' μ hμ weighted hn α raw)) b).token
      (src v) x =
      (obs P V hε hε' (Installation.catalogue (installed P V hε hε' μ hμ weighted hn α raw)) b).token (src v) y)
    (s : Fin 16 × Route m)
    (hen : Placement.enabled
      ((Installation.catalogue (installed P V hε hε' μ hμ weighted hn α raw)).pick y v b).1 s)

include hp hv child hl he

/-- All positive-depth descending requests, including missing ones,
are determined by the parent side of the join. -/
theorem down_joined_presence :
    let j := (cat).pick y v b
    let l := (cat).pick x p b
    Cuts.DownPresence (siteAt v) (j.1,b) (siteAt p) (l.1,b) := by
  intro j l
  obtain ⟨t,ht,st⟩ := child_exists P V k hε hε' x hp child
  let a := (cat).pick x t b
  have ha := down_note P V hε hε' μ hμ weighted hn α raw b (src v) hl ht st hv rfl he
  obtain ⟨⟨_,hw⟩,_⟩ := (present_iff P V hε hε' μ hμ weighted hn α t (a.1,b) raw a.2 x).mp
    (positive x t ht)
  obtain ⟨⟨_,hw'⟩,_⟩ := (present_iff P V hε hε' μ hμ weighted hn α p (l.1,b) raw l.2 x).mp
    (positive x p hp)
  have g := down_presence P V hε hε' μ hμ weighted hn t p (a.1,b) (l.1,b) x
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
  obtain ⟨t,ht,st⟩ := child_exists P V k hε hε' x hp child
  let a := (cat).pick x t b
  have ha := arm_note P V hε hε' μ hμ weighted hn α raw b hk (src v) hl ht st hv rfl he
  obtain ⟨⟨_,hw⟩,_⟩ := (present_iff P V hε hε' μ hμ weighted hn α t (a.1,b) raw a.2 x).mp
    (positive x t ht)
  obtain ⟨⟨_,hw'⟩,_⟩ := (present_iff P V hε hε' μ hμ weighted hn α p (l.1,b) raw l.2 x).mp
    (positive x p hp)
  have g := arm_presence P V hε hε' μ hμ weighted hn t p (a.1,b) (l.1,b) x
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
  obtain ⟨t,ht,st⟩ := child_exists P V k hε hε' x hp child
  let a := (cat).pick x t b
  obtain ⟨ha,_,hz⟩ := down_note P V hε hε' μ hμ weighted hn α raw b
    (src v) hl ht st hv rfl he s hs
  have h : Placement.enabled a.1 s := ha.mpr hen
  have ch : (kids p).Has (src t) := by rwa [st]
  have h₁ := positive x t ht
  have h₂ := positive x p hp
  have g := down_joined_presence P V hε hε' μ hμ weighted hn α raw b hp hv child hl he
  have hr := down_edge P V hε hε' μ hμ weighted hn α t p (a.1,b) (l.1,b) x
    raw a.2 l.2 h₁ h₂ ch rfl ⟨s,h⟩ hs
  refine ⟨((g.parent s hs).mp hen).2,(g.cells s hs).trans (if_pos hen.1),?_⟩
  exact Watch.readAt_transfer (D := D') (D₁ := monitorAt t (a.1,b)) (D₂ := D)
    (i := ⟨s,h⟩) (j := ⟨s,hen⟩) (z := l.2) rfl
    (same_scope P V hε hε' μ hμ weighted hn α t v (a.1,b) (j.1,b) st.symm s h hen)
    hr (hz h hen)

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
  obtain ⟨t,ht,st⟩ := child_exists P V k hε hε' x hp child
  let a := (cat).pick x t b
  obtain ⟨ha,_,hz⟩ := arm_note P V hε hε' μ hμ weighted hn α raw b
    hk (src v) hl ht st hv rfl he s hs
  have hf := forecast_note P V hε hε' μ hμ weighted hn α raw b
    hk (src v) hl ht st hv rfl he s hs
  have h : Placement.enabled a.1 s := ha.mpr hen
  have ch : (kids p).Has (src t) := by rwa [st]
  have h₁ := positive x t ht
  have h₂ := positive x p hp
  have g := arm_joined_presence P V hε hε' μ hμ weighted hn α raw b hp hv child hl he hk
  have hr := arm_edge P V hε hε' μ hμ weighted hn α t p (a.1,b) (l.1,b) x
    raw a.2 l.2 h₁ h₂ ch rfl ⟨s,h⟩ hs
  refine ⟨hr.1,(g.cells s hs).trans (if_pos ((g.parent s hs).mp hen).2),
    (hf.2 h).symm.trans hr.2.1,?_⟩
  exact Watch.readAt_transfer (D := D') (D₁ := monitorAt t (a.1,b)) (D₂ := D)
    (i := ⟨s,h⟩) (j := ⟨s,hen⟩) (z := l.2) rfl
    (same_scope P V hε hε' μ hμ weighted hn α t v (a.1,b) (j.1,b) st.symm s h hen)
    hr.2.2 (hz h hen)

end
end IntervalSums.TurnRead.Physical
