/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.RoleAverages
public import IntervalSums.PacketBudget

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Replacement under an arbitrary feasible flow

Group the errors by a key that may forget the child states. Group the
terms that cancel by a second key that fixes the child states. Local
balances along the ports charge the surviving errors to the budget.
No part of this argument assumes that the flow came from accepted words.
-/
namespace IntervalSums.Flow.System.Feasible
open Finset Upper.NamedKey.GridFit
set_option quotPrecheck false

noncomputable section

variable {U T D J : Type} [Fintype U] [DecidableEq U] [Fintype T] [DecidableEq T]
    {G : System U T} {ρ : U → ℝ} {a : T → ℝ} (F : G.Feasible ρ a)
    [Fintype D] [DecidableEq D] [Fintype J] [DecidableEq J]
    (key : T → D) (group : T → J) (child : J → Branch U)
    (R : D → Type) [∀ d, Fintype (R d)] (C : J → Type) [∀ j, Fintype (C j)]
    (gap : ∀ d, R d → Tree T → ℝ) (cost : ∀ d, R d → ℝ)
    (copy : ∀ j, C j → Branch (Tree T) → T → ℝ)

local notation "fee" => fun t : T => ∑ r, cost (key t) r
local notation "err" => fun x : Tree T => ∑ r, gap (key x.top) r x
local notation "rep" => fun x : Tree T => ∑ r, copy (group x.top) r x.branches x.top

theorem replacement (score : T → ℝ) (target : Tree T → ℝ) (W : Tree T → Prop)
    (budget incoming : T → ℝ) (outgoing : T → Bool → ℝ)
    (hw : F.law.Supports W)
    (ha : ∀ t, 0 < a t → G.kids t = child (group t))
    (hz : ∀ j, 0 < push group a j → ∀ r b, (fiber F group j).avg (copy j r b) = 0)
    (hle : ∀ d, 0 < push key a d → ∀ r,
      |((fiber F key d).bind (fun t => G.graft t F.kernel)).avg (gap d r)| ≤ cost d r)
    (tel : ∀ x : Tree T, G.Accepted x → W x → x.total score - target x =
      x.accumulate (fun y => (err) y + (rep) y))
    (pos : ∀ t b, 0 ≤ outgoing t b)
    (root : ∀ x : Tree T, G.Accepted x → W x → incoming x.top ≤ 0)
    (step : ∀ x : Tree T, G.Accepted x → W x → ∀ t, 0 < x.count t →
      (fee) t + (outgoing t false + outgoing t true) ≤ budget t + incoming t)
    (edge : ∀ x : Tree T, G.Accepted x → W x → ∀ t u, 0 < x.count t → 0 < x.count u →
      ∀ b, G.port t (Wire.side b) = G.port u .source → incoming u ≤ outgoing t b) :
    |F.law.avg (Tree.total score) - F.law.avg target| ≤ F.law.avg (Tree.total budget) := by
  have hc := F.roles_cancel group child ha C copy hz
  have he := F.roles_bound key R gap cost hle
  rw [← Law.avg_sub, F.law.avg_congr (g := Tree.accumulate (fun y => (err) y + (rep) y))
    (fun i hi => tel _ (F.supports i hi) (hw i hi)), Tree.accumulate_add,Law.avg_add,hc,add_zero]
  refine he.trans (F.law.avg_mono fun i hi => ?_)
  have hy := F.supports i hi
  have hx := hw i hi
  exact (hy.2.charge_bound _ budget incoming outgoing pos (step _ hy hx) (edge _ hy hx)).trans
    (add_le_of_nonpos_right (root _ hy hx))

end
end IntervalSums.Flow.System.Feasible
