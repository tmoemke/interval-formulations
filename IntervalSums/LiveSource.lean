/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.DistanceMeet
public import IntervalSums.GridPhysical

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The source of a live computation

The local decision either uses the target block itself, including
a padded argument, or gives an occupied adjacent block. In the latter
case the distance recovered from the turn field is exactly the first
meeting of that pair, even below the target root.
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

variable (v : Choice P V k) (w : Key n m M) (ω : AcceptedWord P × Fin (2^V.H))
    (hv : here P V hε hε' v ω)
    (hw : w.1 = (placement P V hε hε' v μ hμ weighted hn m).choose M ω)
    (hk : m + Full.cap m ≤ k) (weight : Z → ℝ)

include hv hw hk in
theorem live_source (r : Node P V v m) (hr : node P V hε hε' v ω m = some r)
    (hX : r.X = shifted P V ω) (j : Role m)
    (live : (localSchedule P V hε hε' μ hμ weighted hn weight v w).live (src v) j)
    (a : Bool) :
    let b := distance (distances P V m v) (level P V v) j a
    let x := r.x / 2^j.1.val
    ∃ i, i ∈ r.X.occupied (level P V v+j.1.val) ∧ Cuts.indicates j.2.1 a i x ∧
      (i ≠ x → (∀ t, t < b.val → i/2^t ≠ x/2^t) ∧ i/2^b.val = x/2^b.val) := by
  intro b x
  by_cases ha : j.2.1.val a = some true
  · obtain ⟨z,_,_,hz,hpat,_⟩ := live.2
    let d := heights P V μ hμ weighted
    have hc : Cuts.decideSide d (level P V v) (distances P V m v)
        (table P V hε hε' μ hμ weighted hn v w)
        (RankData.level P d.levels z) a (d.anchor ((P.addr z).index,a)) = some true :=
      (congrFun hpat a).trans ha
    change RankData.level P d.levels z = PatternRoles.height (level P V v) j at hz
    rw [hz] at hc
    obtain ⟨i,hi,he⟩ := Cuts.chosen_source (fun x => node P V hε hε' v x m) d hn
      r hr w hw (distances P V m v) j a true _ ha hc
    refine ⟨i,hi,he,fun _ => ?_⟩
    rw [Cuts.indicates,if_pos ha] at he
    have hpos : 0 < (distances P V m v (level P V v+j.1.val) a).val :=
      (Cuts.chosen d (level P V v) (distances P V m v) _ hc).2.1
    have hm := ancestor_distance_meet P V hε hε' v ω hv r hX hk
      j.1.val (Nat.le_of_lt_succ j.1.isLt) a hpos i he
    unfold b distance
    rw [if_pos ha]
    exact ⟨fun t ht => Ne.symm (hm.2 t ht),hm.1.symm⟩
  exact ⟨x,r.X.ancestor_mem r.occ j.1.val,by simp [Cuts.indicates,ha],fun h => (h rfl).elim⟩

end
end IntervalSums.TurnRead.Physical
