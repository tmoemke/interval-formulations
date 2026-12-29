/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketExactTargets

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Restrict the occurrence measure of a sampled tree

Each node contributes its tree's weight if the selector succeeds.
A tree with no selected nodes contributes zero.
-/
namespace IntervalSums.Flow.Law
open Classical Finset
noncomputable section

variable {A B : Type} (L : Law (Tree A)) (pick : Tree A → A → Option B)

def selectedNode (x : Tree A) (a : A) :=
  (pick x a).elim (Law.empty B) Law.pure

def selectedNodes :=
  Law.mix L.weight L.nonneg fun i =>
    Law.mix (fun _ : (L.draw i).Node => (1:ℝ)) (fun _ => zero_le_one)
      (fun j => selectedNode pick (L.draw i) ((L.draw i).tupleAt j))

theorem selectedNodes_avg (f : B → ℝ) :
    (L.selectedNodes pick).avg f =
      L.avg (fun x => x.total (fun t => (pick x t).elim 0 f)) := by
  rw [selectedNodes,mix_avg]
  refine sum_congr rfl fun i _ => congrArg (L.weight i * ·) ?_
  dsimp only
  rw [mix_avg,← Tree.sum_nodes]
  refine sum_congr rfl fun j _ => ?_
  rw [one_mul,selectedNode]
  cases pick (L.draw i) ((L.draw i).tupleAt j) with
  | none => simp [avg,empty]
  | some b => exact pure_avg b f

end
end IntervalSums.Flow.Law
