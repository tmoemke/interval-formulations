/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.DownPresence

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The inherited part of a child context

At fixed upstream tuple and short header, all occupied child contexts
agree on their active descending slots of positive depth. Their decoded
endpoint cells agree there too, including when a request is absent.
Neither conclusion needs the comparison seed.
-/
namespace IntervalSums
open Classical Decorated Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

namespace RankData.Cuts
variable {n m P H : ℕ} {Ω I : Type}
    {p p' q : Placement n m 16 Ω} {w w' a : Context n m P (ExpandedPositions.width 16 m)}

def activeDown (w : Context n m P (ExpandedPositions.width 16 m)) : Set (Fin 16 × Route m) :=
  {s | inherited s ∧ Placement.enabled w.1 s}

/-- Here the first context is at the child, the second is at the parent. -/
structure DownPresence (p : Placement n m 16 Ω) (w : Context n m P (ExpandedPositions.width 16 m))
    (p' : Placement n m 16 Ω) (w' : Context n m P (ExpandedPositions.width 16 m)) : Prop where
  child : ∀ s, continues s →
    (Placement.enabled w.1 (downChildSlot s) ↔ Placement.enabled w'.1 s)
  parent : ∀ s, inherited s →
    (Placement.enabled w.1 s ↔ Placement.fits s.2.1 (Route.level s.2) ∧
      Placement.enabled w'.1 (downParentSlot s))
  cells : ∀ s, inherited s → pathCells p w s =
    if Placement.fits s.2.1 (Route.level s.2) then pathCells p' w' (downParentSlot s) else none

structure DownAgree (p : Placement n m 16 Ω) (w : Context n m P (ExpandedPositions.width 16 m))
    (q : Placement n m 16 Ω) (a : Context n m P (ExpandedPositions.width 16 m)) : Prop where
  enabled : ∀ s, inherited s → (Placement.enabled w.1 s ↔ Placement.enabled a.1 s)
  cells : ∀ s, inherited s → pathCells p w s = pathCells q a s

theorem DownPresence.agree (h : DownPresence p w p' w') (g : DownPresence q a p' w') :
    DownAgree p w q a :=
  ⟨fun s hs => (h.parent s hs).trans (g.parent s hs).symm,
    fun s hs => (h.cells s hs).trans (g.cells s hs).symm⟩

theorem DownAgree.active (h : DownAgree p w q a) :
    activeDown w = activeDown a := by
  ext s
  exact and_congr_right (h.enabled s)

theorem DownAgree.policies [Fintype I] (h : DownAgree p w q a) (d : Heights n I H)
    {u u' : ℕ} (hu : u = u') (α : I → ℝ) (s : Fin 16 × Route m) (hs : inherited s) :
    pathPolicy p w d u α s = pathPolicy q a d u' α s := by
  rw [pathPolicy,pathPolicy,hu,h.cells s hs]

end RankData.Cuts

namespace TurnRead.Physical
variable {n m k M : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (hε : 0 < ε) (hε' : ε ≤ 1) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : EndpointMode) (hn : 0 < n) (v v' t : Choice P V k) (w w' a : Key n m M)
    (ω ω' : AcceptedWord P × Fin (2^V.H))

theorem down_presence (hv : here P V hε hε' v ω)
    (hc' : 0 < (pick P V k hε hε' ω).count v') (child : (kids v').Has (src v))
    (hw : w.1 = (placement P V hε hε' v μ hμ weighted hn m).choose M ω)
    (hw' : w'.1 = (placement P V hε hε' v' μ hμ weighted hn m).choose M ω) :
    Cuts.DownPresence (placement P V hε hε' v μ hμ weighted hn m) w
      (placement P V hε hε' v' μ hμ weighted hn m) w' := by
  have ha := (TurnRead.exact P V k hε hε' ω.1.property ω.2).choose_spec
  obtain ⟨hl',hu,hl,hh⟩ := (Schedule.occupied (carries k) ha.1.2 hc' child).1 hv.2
  obtain ⟨r,hr,hX⟩ := selected P V hε hε' v ω m hv
  obtain ⟨r',hr',hX'⟩ := selected P V hε hε' v' ω m ⟨hc',hl'⟩
  have h := hX'.trans hX.symm
  have hx := r.parent r' h hu hl (Nat.succ_le_succ hh)
  let d := heights P V μ hμ weighted
  let f := fun x => node P V hε hε' v x m
  let g := fun x => node P V hε hε' v' x m
  exact ⟨Cuts.down_child_iff f g d hn r r' hr hr' w w' hw hw' h hu hx,
    Cuts.down_parent_iff f g d hn r r' hr hr' w w' hw hw' h hu hx,
    Cuts.down_cells_eq f g d hn r r' hr hr' w w' hw hw' h hu hx⟩

/-- Two samples use the same parent and header, but may have different
child tuples and headers. Only the common child state has to be labelled. -/
theorem down_agree (hs : src t = src v) (label : (src v).2 ≠ none)
    (child : (kids v').Has (src v))
    (hc : 0 < (pick P V k hε hε' ω).count v)
    (hp : 0 < (pick P V k hε hε' ω).count v')
    (ht : 0 < (pick P V k hε hε' ω').count t)
    (hp' : 0 < (pick P V k hε hε' ω').count v')
    (hw : w.1 = (placement P V hε hε' v μ hμ weighted hn m).choose M ω)
    (ha : a.1 = (placement P V hε hε' t μ hμ weighted hn m).choose M ω')
    (hw' : w'.1 = (placement P V hε hε' v' μ hμ weighted hn m).choose M ω)
    (ha' : w'.1 = (placement P V hε hε' v' μ hμ weighted hn m).choose M ω') :
    Cuts.DownAgree (placement P V hε hε' v μ hμ weighted hn m) w
      (placement P V hε hε' t μ hμ weighted hn m) a := by
  have h := down_presence P V hε hε' μ hμ weighted hn v v' w w' ω ⟨hc,label⟩ hp child hw hw'
  exact h.agree (down_presence P V hε hε' μ hμ weighted hn t v' a w' ω'
    ⟨ht,by rw [hs]; exact label⟩ hp' (by rw [hs]; exact child) ha ha')

end TurnRead.Physical
end
end IntervalSums
