/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.DownTransferWatch

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Descending verifications on a grammar edge

Once both installed contexts have positive mass at the same sample,
every positive-depth verification entry in the child is determined by
the parent transcript. Neither the supplying slot nor the restriction
map uses the word or shift.
-/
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

theorem here_of_slot
    (hw : w.1 = (placement P V hε hε' v μ hμ weighted hn m).choose M ω)
    (y : {s // Placement.enabled w.1 s}) :
    here P V hε hε' v ω := by
  have he := ((Placement.enabled_iff w.1 (placement P V hε hε' v μ hμ weighted hn m)
    ω hw y.val).mp y.property).2
  change (Cuts.entries (fun x => node P V hε hε' v x m) ω y.val.1
    (Route.source y.val.2)).isSome at he
  by_contra hv
  rw [Cuts.entries,absent P V hε hε' v ω m hv] at he
  contradiction

variable (raw : Choice P V k → Key n m M → Fin 16 →
    Raw n m M (ExpandedPositions.width 16 m) (AcceptedWord P × Fin (2^V.H)))
    (z : (watch P V hε hε' μ hμ weighted hn α v w).Transcript)
    (z' : (watch P V hε hε' μ hμ weighted hn α v' w').Transcript)
    (hz : ((installed P V hε hε' μ hμ weighted hn α raw).catalogue.view
      (pick P V k hε hε') v w z).mass ω ≠ 0)
    (hz' : ((installed P V hε hε' μ hμ weighted hn α raw).catalogue.view
      (pick P V k hε hε') v' w' z').mass ω ≠ 0)

include hz hz' in
theorem down_edge (child : (kids v').Has (src v)) (seed : w.2 = w'.2)
    (y : {s // Placement.enabled w.1 s}) (hy : 0 < ((Route.level y.val.2).getD 0).val) :
    let D := watch P V hε hε' μ hμ weighted hn α v w
    let D' := watch P V hε hε' μ hμ weighted hn α v' w'
    D'.readAt D (Cuts.downParentSlot y.val) y z' = some (z y) := by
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
  exact Cuts.down_all (fun x => node P V hε hε' v x m) (fun x => node P V hε hε' v' x m)
    (heights P V μ hμ weighted) hn r r' hr hr' w w' hw hw' seed α h hu hx
    ((src v).2.getD (Turns.memory k 0)) ((src v').2.getD (Turns.memory k 0))
    (by rw [memory P V hε hε' v ω hv r hX]; rfl)
    (by rw [memory P V hε hε' v' ω hv' r' hX']; rfl) y hy

end
end IntervalSums.TurnRead.Physical
