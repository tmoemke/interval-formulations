/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GridEdge
public import IntervalSums.CanonicalCuts
public import IntervalSums.CanonicalOccurrence

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The placement on the actual shifted turn grammar

The rank vector is common to all the tuples of a sample. The interval
and the split are read from a tuple alone. A label is absent on a
continuation of a zero-arc path, which contributes no second rank node.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Decorated Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n m k : ℕ} {S A I Z : Type} [Fintype I] (P : Instance n A S I Z)
    {ε : ℝ} (V : Scale.Reduction n (Scale.scales P) ε)
    (hε : 0 < ε) (hε' : ε ≤ 1) (v : Choice P V k)
    (ω : AcceptedWord P × Fin (2^V.H))

def shifted : RankData n V.H where
  r t := (Scale.ranks P V ω.1.val).r t + ω.2.val
  mono _ _ h := Nat.add_le_add_right ((Scale.ranks P V ω.1.val).mono h) _
  bound t := by
    have := Scale.ranks_le P V ω.1.val t
    have := ω.2.isLt
    rw [pow_succ]
    omega

def cuts : Cuts :=
  ⟨(src v).1.lo.val,(src v).1.hi.val+1,pivotAt v⟩

abbrev Node (m : ℕ) := Cuts.Realized n V.H m (src v).1.level.val (cuts P V v)

def here :=
  0 < (pick P V k hε hε' ω).count v ∧ (src v).2 ≠ none

theorem realize (m : ℕ) (hv : here P V hε hε' v ω) :
    ∃ r : Node P V v m, r.X = shifted P V ω := by
  have ha := (TurnRead.exact P V k hε hε' ω.1.property ω.2).choose_spec
  obtain ⟨T,j,hc,ho,hs⟩ := canonical_occurrence (R := shifted P V ω)
    (y := pick P V k hε hε' ω) ha.1 ha.2.2 hv.1 hv.2
  have hh : (cuts P V v).Correct (shifted P V ω) m (src v).1.level.val j := by
    rw [cuts,hs]
    exact hc.correct ho m
  exact ⟨⟨_,j,hc.occupied.mpr ho,hh⟩,rfl⟩

def node (m : ℕ) : Option (Node P V v m) :=
  if h : here P V hε hε' v ω then some (realize P V hε hε' v ω m h).choose else none

theorem selected (m : ℕ) (hv : here P V hε hε' v ω) :
    ∃ r, node P V hε hε' v ω m = some r ∧ r.X = shifted P V ω :=
  ⟨_,dif_pos hv,(realize P V hε hε' v ω m hv).choose_spec⟩

theorem absent (m : ℕ) (hv : ¬here P V hε hε' v ω) :
    node P V hε hε' v ω m = none := dif_neg hv

variable (μ : I → ℝ) (hμ : ∀ i, 0 ≤ μ i) (weighted : EndpointMode) (hn : 0 < n)

def heights : Heights n I V.H := ⟨P.query,Scale.levels P V,μ,hμ,weighted⟩

def placement (m : ℕ) :
    Placement n m 16 (AcceptedWord P × Fin (2^V.H)) :=
  Cuts.placement (fun ω => node P V hε hε' v ω m) (heights P V μ hμ weighted) hn

variable {M : ℕ} (w : Context n m M (ExpandedPositions.width 16 m))

def routing : Placement.Routing m 16 :=
  Placement.routes id (src v).1.level.val ((src v).2.getD (Turns.memory k 0)) w.1
    (Function.Embedding.refl _)

theorem every_path (hv : here P V hε hε' v ω)
    (hw : w.1 = (placement P V hε hε' v μ hμ weighted hn m).choose M ω) :
    ∃ r, node P V hε hε' v ω m = some r ∧ r.X = shifted P V ω ∧
      ∀ z : r.X.Paths m (src v).1.level.val r.x,
        ∃ j : (routing P V v w).Y, (routing P V v w).slot j = Paths.slot Cuts.colors z := by
  obtain ⟨r,hr,hX⟩ := selected P V hε hε' v ω m hv
  refine ⟨r,hr,hX,fun z => ⟨⟨Paths.slot Cuts.colors z,?_⟩,rfl⟩⟩
  exact Cuts.enabled (fun x => node P V hε hε' v x m) (heights P V μ hμ weighted) hn r hr w hw z

end
end IntervalSums.TurnRead.Physical
