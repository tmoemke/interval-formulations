/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.BlockCoordinates

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Search policies from the two endpoint cells

A singleton source admits both incident anchors. A neighboring source
uses just the specified argument. The index type keeps tied incidences
separate. Missing endpoints yield zero weight at every incidence.
-/
namespace IntervalSums.Upper.NamedKey.ExpandedPositions.Heights
open Classical Finset Anchor GridFit
noncomputable section

attribute [local instance] Policy.fin

variable {n H : ℕ} {I : Type} [Fintype I] (d : Heights n I H) (h : ℕ)
    (T : ℕ → ℝ) (α : I → ℝ) (dir : Option Bool) (cells : Option (Cell × Cell))

def eligibleAt (j : I × Bool) : Prop :=
  d.levels.height j.1 = h ∧ (dir = none ∨ dir = some j.2) ∧
    match cells with
    | none => False
    | some (l,r) => Certified T l r (d.anchor j)

def policyAt : Policy where
  R := I × Bool
  fin := inferInstance
  α j := if d.eligibleAt h T dir cells j then α j.1 else 0
  u j := T (d.anchor j)

def certifiedWeight (j : I × Bool) : ℝ :=
  if d.eligibleAt h (d.T h) dir cells j then α j.1 else 0

def policy : Policy := d.policyAt h (d.T h) α dir cells

theorem policy_weight (j : I × Bool) :
    (d.policy h α dir cells).α j = d.certifiedWeight h α dir cells j := rfl

theorem policy_coord (j : I × Bool) :
    (d.policy h α dir cells).u j = d.T h (d.anchor j) := rfl

theorem policyAt_sum (f : ℝ → ℝ) :
    let p := d.policyAt h T α dir cells
    (∑ j, p.α j * f (p.u j)) =
      ∑ j : I × Bool, if d.eligibleAt h T dir cells j then
        α j.1 * f (T (d.anchor j)) else 0 := by
  simp only [policyAt,ite_mul,zero_mul]

theorem policy_sum (f : ℝ → ℝ) :
    let p := d.policy h α dir cells
    (∑ j, p.α j * f (p.u j)) =
      ∑ j : I × Bool, if d.eligibleAt h (d.T h) dir cells j then
        α j.1 * f (d.T h (d.anchor j)) else 0 :=
  d.policyAt_sum h (d.T h) α dir cells f

theorem policyAt_eq {h' : ℕ} {T' : ℕ → ℝ} {β : I → ℝ}
    {dir' : Option Bool} {cells' : Option (Cell × Cell)}
    (hh : h = h') (ht : T = T') (ha : α = β) (hd : dir = dir') (hc : cells = cells') :
    d.policyAt h T α dir cells = d.policyAt h' T' β dir' cells' := by
  rw [hh,ht,ha,hd,hc]

theorem policy_eq {h' : ℕ} {β : I → ℝ} {dir' : Option Bool} {cells' : Option (Cell × Cell)}
    (hh : h = h') (ha : α = β) (hd : dir = dir') (hc : cells = cells') :
    d.policy h α dir cells = d.policy h' β dir' cells' := by
  rw [hh,ha,hd,hc]

/-- Weights outside the certified incidences can vary freely. -/
theorem policy_eq_on {β : I → ℝ}
    (ha : ∀ j, d.eligibleAt h (d.T h) dir cells j → α j.1 = β j.1) :
    d.policy h α dir cells = d.policy h β dir cells := by
  have he : d.certifiedWeight h α dir cells = d.certifiedWeight h β dir cells := by
    funext j
    unfold certifiedWeight
    split
    · exact ha j ‹_›
    rfl
  exact congrArg (fun w => (⟨I × Bool,inferInstance,w,fun j => d.T h (d.anchor j)⟩ : Policy)) he

theorem certifiedWeight_none (j : I × Bool) : d.certifiedWeight h α dir none j = 0 := by
  simp [certifiedWeight,eligibleAt]

theorem certifiedWeight_some (l r : Cell) (j : I × Bool) :
    d.certifiedWeight h α dir (some (l,r)) j =
      if d.levels.height j.1 = h ∧ (dir = none ∨ dir = some j.2) ∧
        Certified (d.T h) l r (d.anchor j) then α j.1 else 0 := by
  unfold certifiedWeight
  split
  · exact (if_pos ‹d.eligibleAt h (d.T h) dir (some (l,r)) j›).symm
  · exact (if_neg ‹¬ d.eligibleAt h (d.T h) dir (some (l,r)) j›).symm

theorem policy_sound {l r : Cell} {L U : ℕ}
    (hl : l.Contains (d.T h L)) (hr : r.Contains (d.T h (U+1))) (j : I × Bool)
    (hw : (d.policy h α dir (some (l,r))).α j ≠ 0) :
    d.levels.height j.1 = h ∧ (dir = none ∨ dir = some j.2) ∧
      L ≤ d.anchor j ∧ d.anchor j ≤ U := by
  rw [policy_weight,certifiedWeight_some] at hw
  split at hw
  · rename_i ok
    exact ⟨ok.1,ok.2.1,certified_sound (d.separated h) hl hr ok.2.2⟩
  contradiction

theorem policy_none_sum (f : ℝ → ℝ) :
    let p := d.policy h α dir none
    (∑ j, p.α j * f (p.u j)) = 0 := by
  refine (d.policy_sum h α dir none f).trans ?_
  simp [eligibleAt]

theorem policy_some_sum (l r : Cell) (f : ℝ → ℝ) :
    let p := d.policy h α dir (some (l,r))
    (∑ j, p.α j * f (p.u j)) =
      ∑ j : I × Bool, if d.levels.height j.1 = h ∧ (dir = none ∨ dir = some j.2) ∧
        Certified (d.T h) l r (d.anchor j) then α j.1 * f (d.T h (d.anchor j)) else 0 := by
  dsimp only
  apply sum_congr rfl
  intro j _
  rw [policy_weight,policy_coord,certifiedWeight_some,ite_mul,zero_mul]

theorem policy_neighbor_sum (l r : Cell) (a : Bool) (f : ℝ → ℝ) :
    let p := d.policy h α (some a) (some (l,r))
    (∑ j, p.α j * f (p.u j)) =
      ∑ i : I, if d.levels.height i = h ∧ Certified (d.T h) l r (d.anchor (i,a)) then
        α i * f (d.T h (d.anchor (i,a))) else 0 := by
  refine (d.policy_some_sum h α (some a) l r f).trans ?_
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  cases a <;> simp

end
end IntervalSums.Upper.NamedKey.ExpandedPositions.Heights
