/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.ArmPresence

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Arm presence on the shifted grammar

Two samples can change both the child tuple and its short header.
When the upstream tuple and its header agree, one remembered turn
determines exactly the same arm slots and decoded cells in the child.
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

def activeArm (w : Context n m P (ExpandedPositions.width 16 m)) : Set (Fin 16 × Route m) :=
  {s | beforeMeeting s ∧ Placement.enabled w.1 s}

/-- Here the first context is at the child, the second is at the parent. -/
structure ArmPresence (bit : ℕ) (p : Placement n m 16 Ω)
    (w : Context n m P (ExpandedPositions.width 16 m))
    (p' : Placement n m 16 Ω) (w' : Context n m P (ExpandedPositions.width 16 m)) : Prop where
  parent : ∀ s, beforeMeeting s →
    (Placement.enabled w.1 s ↔ Placement.enabled w'.1 (upSlot s) ∧ bit = armBit (upSlot s))
  cells : ∀ s, beforeMeeting s → pathCells p w s =
    if bit = armBit (upSlot s) then pathCells p' w' (upSlot s) else none

structure ArmAgree (p : Placement n m 16 Ω) (w : Context n m P (ExpandedPositions.width 16 m))
    (q : Placement n m 16 Ω) (a : Context n m P (ExpandedPositions.width 16 m)) : Prop where
  enabled : ∀ s, beforeMeeting s → (Placement.enabled w.1 s ↔ Placement.enabled a.1 s)
  cells : ∀ s, beforeMeeting s → pathCells p w s = pathCells q a s

theorem ArmPresence.agree {bit : ℕ} (h : ArmPresence bit p w p' w') (g : ArmPresence bit q a p' w') :
    ArmAgree p w q a :=
  ⟨fun s hs => (h.parent s hs).trans (g.parent s hs).symm,
    fun s hs => (h.cells s hs).trans (g.cells s hs).symm⟩

theorem ArmAgree.active (h : ArmAgree p w q a) :
    activeArm w = activeArm a := by
  ext s
  exact and_congr_right (h.enabled s)

theorem ArmAgree.policies [Fintype I] (h : ArmAgree p w q a) (d : Heights n I H)
    {u u' : ℕ} (hu : u = u') (α : I → ℝ) (s : Fin 16 × Route m) (hs : beforeMeeting s) :
    pathPolicy p w d u α s = pathPolicy q a d u' α s := by
  rw [pathPolicy,pathPolicy,hu,h.cells s hs]

end RankData.Cuts

namespace TurnRead.Physical
variable {n m k M : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (hε : 0 < ε) (hε' : ε ≤ 1) (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i)
    (weighted : EndpointMode) (hn : 0 < n) (v v' t : Choice P V k) (w w' a : Key n m M)
    (ω ω' : AcceptedWord P × Fin (2^V.H))

def childBit := ((src v).2.getD (Turns.memory k 0)).val % 2

theorem arm_presence (hk : 0 < k) (hv : here P V hε hε' v ω)
    (hc' : 0 < (pick P V k hε hε' ω).count v') (child : (kids v').Has (src v))
    (hw : w.1 = (placement P V hε hε' v μ hμ weighted hn m).choose M ω)
    (hw' : w'.1 = (placement P V hε hε' v' μ hμ weighted hn m).choose M ω) :
    Cuts.ArmPresence (childBit P V v) (placement P V hε hε' v μ hμ weighted hn m) w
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
  have hb : childBit P V v = r.x%2 := by
    rw [childBit,memory P V hε hε' v ω hv r hX]
    simpa using Turns.suffix (K := k) (k := 1) hk r.x
  rw [hb]
  exact ⟨Cuts.arm_parent_iff f g d hn r r' hr hr' w w' hw hw' h hu hx,
    Cuts.arm_cells_eq f g d hn r r' hr hr' w w' hw hw' h hu hx⟩

/-- Two samples use the same parent and header, but may have different
child tuples and headers. Only the common child state has to be labelled. -/
theorem arm_agree (hk : 0 < k) (hs : src t = src v) (label : (src v).2 ≠ none)
    (child : (kids v').Has (src v))
    (hc : 0 < (pick P V k hε hε' ω).count v)
    (hp : 0 < (pick P V k hε hε' ω).count v')
    (ht : 0 < (pick P V k hε hε' ω').count t)
    (hp' : 0 < (pick P V k hε hε' ω').count v')
    (hw : w.1 = (placement P V hε hε' v μ hμ weighted hn m).choose M ω)
    (ha : a.1 = (placement P V hε hε' t μ hμ weighted hn m).choose M ω')
    (hw' : w'.1 = (placement P V hε hε' v' μ hμ weighted hn m).choose M ω)
    (ha' : w'.1 = (placement P V hε hε' v' μ hμ weighted hn m).choose M ω') :
    Cuts.ArmAgree (placement P V hε hε' v μ hμ weighted hn m) w
      (placement P V hε hε' t μ hμ weighted hn m) a := by
  have h := arm_presence P V hε hε' μ hμ weighted hn v v' w w' ω hk ⟨hc,label⟩ hp child hw hw'
  have g := arm_presence P V hε hε' μ hμ weighted hn t v' a w' ω' hk
    ⟨ht,by rw [hs]; exact label⟩ hp' (by rw [hs]; exact child) ha ha'
  have hb : childBit P V t = childBit P V v := by rw [childBit,childBit,hs]
  rw [hb] at g
  exact h.agree g

end TurnRead.Physical
end
end IntervalSums
