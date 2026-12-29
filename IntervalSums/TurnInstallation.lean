/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.TurnEdge

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Installing the shifted turn grammar in the catalogue

Each tuple uses the placement computed from its occupied block.
The choice of local search and verification policies leaves the
physical layout fixed. Every nonzero labelled context contains
the verification positions prescribed by the shifted ranks.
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
    (weighted : EndpointMode) (hn : 0 < n)

abbrev Key (n m M : ℕ) := Context n m M (ExpandedPositions.width 16 m)

def distances (m : ℕ) (v : Choice P V k) := distancesAt m id (src v)

def level (v : Choice P V k) := (src v).1.level.val

variable (raw : Choice P V k → Key n m M → Fin 16 →
    Raw n m M (ExpandedPositions.width 16 m) (AcceptedWord P × Fin (2^V.H)))
    (verify : ∀ (v : Choice P V k) (w : Key n m M), (routing P V v w).Y → Policy)
    (search : ∀ (v : Choice P V k) (_ : Key n m M),
      Reserved (distances P V m v) (level P V v) → Bool → Policy)

def install : Installation n m M (ExpandedPositions.width 16 m) 16
    (AcceptedWord P × Fin (2^V.H)) (Choice P V k) :=
  Placement.install (fun v => placement P V hε hε' v μ hμ weighted hn m)
    (fun v w => routing P V v w) raw (distances P V m) (level P V) verify search

theorem fixed
    (verify' : ∀ (v : Choice P V k) (w : Key n m M), (routing P V v w).Y → Policy)
    (search' : ∀ (v : Choice P V k) (_ : Key n m M),
      Reserved (distances P V m v) (level P V v) → Bool → Policy) :
    (install P V hε hε' μ hμ weighted hn raw verify search).catalogue.layout (pick P V k hε hε') =
    (install P V hε hε' μ hμ weighted hn raw verify' search').catalogue.layout (pick P V k hε hε') :=
  Placement.same_layout (fun v => placement P V hε hε' v μ hμ weighted hn m)
    (fun v w => routing P V v w) raw (distances P V m) (level P V) verify search
    (pick P V k hε hε') verify' search'

theorem covered (v : Choice P V k) (w : Key n m M)
    (z : ((Placement.supplies (fun v => placement P V hε hε' v μ hμ weighted hn m)
      (fun v w => routing P V v w) v w).watch (verify v w)).Transcript)
    (ω : AcceptedWord P × Fin (2^V.H)) (label : (src v).2 ≠ none)
    (hz : ((install P V hε hε' μ hμ weighted hn raw verify search).catalogue.view
      (pick P V k hε hε') v w z).mass ω ≠ 0) :
    ∃ r, node P V hε hε' v ω m = some r ∧ r.X = shifted P V ω ∧
      (src v).2 = some (Turns.memory k r.x) ∧
      ∀ p : r.X.Paths m (src v).1.level.val r.x,
        ∃ j : (routing P V v w).Y, (routing P V v w).slot j = Paths.slot Cuts.colors p := by
  obtain ⟨⟨hc,hw⟩,_⟩ := (Placement.present_iff
    (fun v => placement P V hε hε' v μ hμ weighted hn m) (fun v w => routing P V v w)
    raw (distances P V m) (level P V) verify search (pick P V k hε hε') v w z ω).mp hz
  have hv : here P V hε hε' v ω := ⟨hc,label⟩
  obtain ⟨r,hr,hX,hp⟩ := every_path P V hε hε' v ω μ hμ weighted hn w hv hw
  exact ⟨r,hr,hX,memory P V hε hε' v ω hv r hX,hp⟩

end
end IntervalSums.TurnRead.Physical
