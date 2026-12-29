/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketExactSelection
public import IntervalSums.PacketPairSample

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Unweighted comparison errors on a single physical argument

Each differing pivot contributes one disagreement at the fixed anchor.
The resolution and factor two enter only when measuring displacement.
-/
namespace IntervalSums.TurnRead.Physical
open Classical Decorated Flow Flow.System Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions RankData
  Comparison Comparison.Pivot Comparison.Pivot.Band
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

namespace PairSample

variable {n H m M : ℕ} {I : Type} [Fintype I] (D : Heights n I H)
  (h : ℕ) (d : Fin (Full.cap m)) (dir : Option Bool)
  (α : I → ℝ) (x : PairSample m M)

def disagreements (u : ℕ) : ℝ :=
  ∑ i, if ((x.origin D h d).W ()).positions i ≤ D.T h u ↔
    (x.origin D h d).vector (x.search D h d dir α) () i ≤ D.T h u then 0 else 1

theorem disagreements_nonneg (u : ℕ) : 0 ≤ x.disagreements D h d dir α u := by
  apply Finset.sum_nonneg
  intro i _
  split <;> norm_num

end PairSample

namespace Packet

variable {n m k M : ℕ} {S A I Z W : Type} [Fintype I] {P : Instance n A S I Z}
    {ε : ℝ} {V : Scale.Reduction n (Scale.scales P) ε}
    {hε : 0 < ε} {hε' : ε ≤ 1} {μ : I → ℝ} {hμ : ∀ i, 0 ≤ μ i}
    {weighted : EndpointMode} {hn : 0 < n} {α : I → ℝ}
    {raw : Choice P V k → Key n m M → Fin 16 →
      Raw n m M (ExpandedPositions.width 16 m) (Samples P V)}

variable (p : Packet P V hε hε' μ hμ weighted hn α raw W)
    (R : RankData n V.H) (z : Z) (b : Bool)

def rawPair : PairSample m M :=
  ⟨R.block p.height (R.index p.height (endpointCut P z b)),
    R.block p.height (R.index p.height (P.addr z).cut),p.seed⟩

def rawCharge : ℝ :=
  match p.selection z b with
  | none => 0
  | some c =>
    let dir := if c then some b else none
    let d := if c then distances P V m p.tuple p.height b else PatternRoles.singleton m
    2 / (2:ℝ)^(m-d.val/2) * (p.rawPair R z b).disagreements
      (heights P V μ hμ weighted) p.height d dir α (endpointCut P z b).val

theorem rawCharge_nonneg : 0 ≤ p.rawCharge R z b := by
  unfold rawCharge
  split
  · exact le_rfl
  exact mul_nonneg (by positivity) (PairSample.disagreements_nonneg ..)

end Packet

end
end IntervalSums.TurnRead.Physical
