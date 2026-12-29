/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AdaptiveCapCount
public import IntervalSums.CutWordFlow

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Corollary 14. The capacity lift and both projections

Only the root and rule masses are variables. The projection is specified
coordinatewise, with one common distribution for all coordinates. -/
namespace IntervalSums.Adaptive.Cap.Layout
open CutCommonWord CutCommonWord.Grammar Flow
noncomputable section

variable {S R A D : Type} {n : ℕ} {G : Grammar S R A} (L : Layout G n) (P : Config n)
    (g : D → R → ℝ)

/-- Negative capacities are represented by a margin greater than the
available capacity. The support condition then has no solutions. -/
def hull (δ : ℕ) (y : D → ℝ) : Prop :=
  ∃ K : Law (Result R A), K.Normal ∧
    K.Supports (fun x => Accepted G x.1 x.2 ∧ L.Safe P δ x.1) ∧
    ∀ d, y d = K.avg (total (g d))

variable [Fintype S] [Fintype R] [DecidableEq S] [DecidableEq (Store P)]

def lift (y : D → ℝ) : Prop :=
  ∃ ρ a, (L.expand P).Feasible ρ a ∧
    ∀ d, y d = ∑ t, a t * g d (L.erase P t)

/-- Every feasible point is the expectation of outputs of feasible
derivations, with all coordinates realized simultaneously. -/
theorem lift_sound {y : D → ℝ} (h : L.lift P g y) : L.hull P g 0 y := by
  obtain ⟨ρ,a,h,ha⟩ := h
  refine ⟨h.law.map (fun x => (x.1.map (L.erase P),x.2)),h.normal,
    fun i hi => L.sound P (h.supports i hi),fun d => ?_⟩
  rw [ha,Law.map_avg]
  refine (h.avg_total (g d ∘ L.erase P)).symm.trans ?_
  apply h.law.avg_congr
  intro i hi
  exact congrArg List.sum (List.map_map ..).symm

/-- Lift each support point before taking expectations. -/
theorem lift_complete {y : D → ℝ} (h : L.hull P g (P.C*P.h) y) : L.lift P g y := by
  obtain ⟨K,hn,hs,hy⟩ := h
  classical
  have pick (x : Result R A) : ∃ ts : List (L.Rule P),
      (Accepted G x.1 x.2 ∧ L.Safe P (P.C*P.h) x.1) →
        Accepted (L.expand P) ts x.2 ∧ ts.map (L.erase P) = x.1 := by
    by_cases h : Accepted G x.1 x.2 ∧ L.Safe P (P.C*P.h) x.1
    · obtain ⟨vs,hv⟩ := L.complete P h.1 h.2
      exact ⟨vs,fun _ => hv⟩
    · exact ⟨[],fun e => (h e).elim⟩
  choose z hz using pick
  let K' := K.map (fun x => (z x,x.2))
  have hs' : K'.Supports (fun x => Accepted (L.expand P) x.1 x.2) :=
    fun i hi => (hz _ (hs i hi)).1
  obtain ⟨ρ,a,ha,e⟩ := of_law K' hn hs'
  refine ⟨ρ,a,ha,fun d => ?_⟩
  rw [hy,← e (fun t => g d (L.erase P t))]
  unfold K'
  rw [Law.map_avg]
  apply K.avg_congr
  intro i hi
  change ((K.draw i).1.map (g d)).sum = ((z (K.draw i)).map (g d ∘ L.erase P)).sum
  rw [← List.map_map,(hz _ (hs i hi)).2]

omit [DecidableEq S] [DecidableEq (Store P)] in
/-- Count a balance as two inequalities, a nonnegative variable as one,
and impose one upper bound of zero on each forbidden root mass. -/
theorem inequalities :
    Fintype.card (L.Rule P) + 4 * Fintype.card (S × Store P) + 2 ≤
      (Fintype.card R + 4 * Fintype.card S) *
      2 ^ (200 * Machine.digits P.C * (1 + P.T/P.C)) + 2 := by
  apply Nat.add_le_add_right
  rw [Nat.add_mul,Nat.mul_assoc 4]
  have h := Nat.pow_le_pow_right (n := 2) (by decide) (bits_le P)
  exact Nat.add_le_add ((L.rule_count P).trans (Nat.mul_le_mul_left _ h))
    (Nat.mul_le_mul_left _ ((state_count (S := S) P).trans (Nat.mul_le_mul_left _ h)))

/-- Corollary 14, for all additive output maps. -/
theorem capacity_lift :
    (∀ y, L.hull P g (P.C*P.h) y → L.lift P g y) ∧
    (∀ y, L.lift P g y → L.hull P g 0 y) :=
  ⟨fun _ => L.lift_complete P g,fun _ => L.lift_sound P g⟩

end
end IntervalSums.Adaptive.Cap.Layout
