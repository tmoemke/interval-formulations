/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.SignedLists

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Sampling on groups with different sets of roles

Only positive rows must agree on their child states for exact cancellation.
The local absolute bounds can use a second key that forgets those states.
-/
namespace IntervalSums.Flow
open Finset
noncomputable section

namespace Tree
variable {T : Type}

def branches : Tree T → Branch (Tree T)
  | .leaf _ => .leaf
  | .unary _ x => .unary x
  | .split _ x y => .split x y

@[simp] theorem branches_join (t : T) (d : Branch (Tree T)) : (join t d).branches = d := by
  cases d <;> rfl

@[simp] theorem top_join (t : T) (d : Branch (Tree T)) : (join t d).top = t := by
  cases d <;> rfl

end Tree

namespace System.Feasible
variable {S T D : Type} [Fintype S] [DecidableEq S] [Fintype T]
    {G : System S T} {ρ : S → ℝ} {a : T → ℝ} (h : G.Feasible ρ a)
    [Fintype D] [DecidableEq D] (key : T → D)

theorem avg_indexed (f : D → Tree T → ℝ) :
    h.law.avg (Tree.accumulate fun x => f (key x.top) x) =
      ∑ b, push key a b * ((fiber h key b).bind (fun t => G.graft t h.kernel)).avg (f b) := by
  rw [h.avg_accumulate, ← sum_fiberwise univ key]
  refine sum_congr rfl fun b _ => ?_
  rw [Law.bind_avg,fiber_avg]
  rcases (fiber_nonneg h key b).eq_or_lt with hz|hp
  · have hh : ∀ t ∈ univ.filter (fun t => key t = b), a t = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun _ _ => h.nonneg _)).mp hz.symm
    rw [← hz,zero_mul]
    exact sum_eq_zero fun t ht => by rw [hh t ht,zero_mul]
  rw [mul_div_cancel₀ _ hp.ne']
  refine sum_congr rfl fun t ht => congrArg (a t * ·) ?_
  refine Law.avg_congr _ fun i hi => ?_
  rw [G.graft_top h.kernel t i hi,(mem_filter.mp ht).2]

theorem total_indexed (cost : D → ℝ) :
    h.law.avg (Tree.total fun t => cost (key t)) =
      ∑ b, push key a b * cost b := by
  rw [h.avg_total, ← sum_fiberwise univ key]
  refine sum_congr rfl fun b _ => ?_
  rw [push,sum_mul]
  exact sum_congr rfl fun t ht => by rw [(mem_filter.mp ht).2]

theorem roles_bound (R : D → Type) [∀ b, Fintype (R b)]
    (gap : ∀ b, R b → Tree T → ℝ) (cost : ∀ b, R b → ℝ)
    (le : ∀ b, 0 < push key a b → ∀ r,
      |((fiber h key b).bind (fun t => G.graft t h.kernel)).avg (gap b r)| ≤ cost b r) :
    |h.law.avg (Tree.accumulate (fun x => ∑ r, gap (key x.top) r x))| ≤
      h.law.avg (Tree.total (fun t => ∑ r, cost (key t) r)) := by
  rw [h.avg_indexed key (fun b x => ∑ r, gap b r x),
    h.total_indexed key (fun b => ∑ r, cost b r)]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
  rw [abs_mul,abs_of_nonneg (fiber_nonneg h key b)]
  rcases (fiber_nonneg h key b).eq_or_lt with hz|hp
  · rw [← hz,zero_mul,zero_mul]
  apply mul_le_mul_of_nonneg_left _ hp.le
  rw [Law.avg_sum _ (gap b)]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => le b hp r)

theorem roles_cancel (states : D → Branch S)
    (agree : ∀ t, 0 < a t → G.kids t = states (key t))
    (R : D → Type) [∀ b, Fintype (R b)]
    (gap : ∀ b, R b → Branch (Tree T) → T → ℝ)
    (hz : ∀ b, 0 < push key a b → ∀ r d, (fiber h key b).avg (gap b r d) = 0) :
    h.law.avg (Tree.accumulate (fun x => ∑ r, gap (key x.top) r x.branches x.top)) = 0 := by
  rw [h.avg_indexed key (fun b x => ∑ r, gap b r x.branches x.top)]
  refine sum_eq_zero fun b _ => ?_
  rcases (fiber_nonneg h key b).eq_or_lt with he|hp
  · rw [← he,zero_mul]
  refine mul_eq_zero_of_right _ ?_
  let L := (states b).law h.kernel
  let F := fun t d => ∑ r, gap b r d t
  rw [Law.bind_avg]
  have ht : ∀ t, 0 < (if key t = b then a t / push key a b else 0) →
      (G.graft t h.kernel).avg (fun x => ∑ r, gap b r x.branches x.top) = L.avg (F t) := by
    intro t ha
    split at ha
    · rename_i htb
      rw [graft_eq,agree t ((div_pos_iff_of_pos_right hp).mp ha),htb,Law.map_avg]
      simp only [Tree.branches_join,Tree.top_join]
      rfl
    · exact (lt_irrefl _ ha).elim
  rw [(fiber h key b).avg_congr
    (f := fun t => (G.graft t h.kernel).avg (fun x => ∑ r, gap b r x.branches x.top))
    (g := fun t => L.avg (F t)) ht]
  have swap : (fiber h key b).avg (fun t => L.avg (F t)) =
      L.avg (fun d => (fiber h key b).avg (fun t => F t d)) := by
    simp only [Law.avg,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [swap]
  have zero (d) : (fiber h key b).avg (fun t => F t d) = 0 := by
    rw [Law.avg_sum _ (fun r => gap b r d)]
    exact sum_eq_zero fun r _ => hz b hp r d
  simp_rw [zero]
  simp [Law.avg]

end System.Feasible
end
end IntervalSums.Flow
