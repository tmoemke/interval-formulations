/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineGramBudgetCompile
public import IntervalSums.MachineGramCoords

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Canonical incident queries

At a fixed height and endpoint use the first incident query in the
input list. A query chosen at both endpoints still gets mass one.
-/
namespace IntervalSums.Machine.GramLP.Request
open TurnRead.Physical Upper Upper.NamedKey Upper.NamedKey.ExpandedPositions
open scoped Classical
noncomputable section

variable {n : ℕ} {S A I Z : Type} (p : Request S A I Z n)

def hits (h t : ℕ) (u : I) := decide (p.d.level p.ε p.qs u = h ∧
  (p.d.endpoints (u,false) = t ∨ p.d.endpoints (u,true) = t))

def incident (h t : ℕ) := (p.qs.data.filter (p.hits h t)).head?

def chosen (u : I) (b : Bool) :=
  p.incident (p.d.level p.ε p.qs u) (p.d.endpoints (u,b)) = some u

def representative (u : I) : ℚ := if p.chosen u false ∨ p.chosen u true then 1 else 0

theorem representative_nonneg (u : I) : 0 ≤ (p.representative u : ℝ) := by
  unfold representative
  split <;> simp

theorem representative_le (u : I) : (p.representative u : ℝ) ≤ 1 := by
  unfold representative
  split <;> simp

end
end IntervalSums.Machine.GramLP.Request
