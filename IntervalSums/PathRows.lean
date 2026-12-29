/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PathCost
public import IntervalSums.CountCost

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Forgetting the other cells along a route

The ordinary source may expose more names than survive to the meeting.
For a fixed mark, partition the source occurrences by their restricted
descriptors and sum the raw record masses in each part. This gives
exactly the same total comparison cost. Along an edge only these
restricted entries need to be conserved.
-/
namespace IntervalSums.Comparison.Pivot.Band
open Classical Finset Flow Decorated
noncomputable section

variable {a D d f U : ℕ} {hU : 0 < U} {c : Anchor.Cell} {C I : Type} [Fintype I]

namespace PathData
variable {j : Fin (perfect a).size} (α r : I → ℝ) (t : Seed U hU) (i : I)
    {V S : Type} [Fintype V] [DecidableEq S]

abbrev Rows (a D d f U : ℕ) (c : Anchor.Cell) (j : Fin (perfect a).size) :=
  PathData a D d f c j → Weights a d U

def total (w : Rows a D d f U c j) := ∑ v, cost v α r t i (w v)

theorem total_mono {w w' : Rows a D d f U c j}
    (h : ∀ v y, ∀ e ∈ Stable.visible (perfect a) 1 a U {j}, w v y e ≤ w' v y e) :
    total α r t i w ≤ total α r t i w' :=
  sum_le_sum fun v _ => monotone v α r t i (h v)

@[simp] theorem total_zero : total α r t i (fun (_ : PathData a D d f c j) _ _ => 0) = 0 := by
  simp [total,cost]

theorem total_nonneg {w : Rows a D d f U c j}
    (h : ∀ v y, ∀ e ∈ Stable.visible (perfect a) 1 a U {j}, 0 ≤ w v y e) :
    0 ≤ total α r t i w :=
  (total_zero (j := j) (c := c) (D := D) (f := f) (d := d) α r t i).symm.le.trans
    (total_mono α r t i h)

theorem total_balance (G : System S V) (s : S) (w : V → Rows a D d f U c j)
    (h : ∀ v y, ∀ e ∈ Stable.visible (perfect a) 1 a U {j},
      Conserved G s (fun b => w b v y e)) :
    Conserved G s (fun b => total α r t i (w b)) := by
  classical
  have hc := combine (G := G) (i := s)
    (fun (v : PathData a D d f c j) b => cost v α r t i (w b v)) (fun _ => 1)
    (fun v => conserved v α r t i G s (fun b => w b v) (h v))
  simpa only [mul_one,total] using hc

end PathData
namespace Full

variable {B : Type} {W : Rules B} {n H E : ℕ} {A S Y Z : Type}
    {P : Instance n A S Y Z} {X : Fin n → A → ℕ} {δ : ℝ} {O : Type} [Fintype O]
    (α r : I → ℝ) (u : O → Full a D d f c) (L : ∀ o, Tables (u o) C U hU)
    (atTuple : O → Tuple P X δ H E W)
    (t : Seed U hU) (i : I) (j : Fin (perfect a).size) (b : Tuple P X δ H E W)

def pathRows : PathData.Rows a D d f U c j :=
  fun v y e => ∑ o ∈ (univ.filter (fun o => atTuple o = b)).filter
    (fun o => only (u o) j = v), weights (u o) (L o) t j y e

theorem atSource_path :
    atSource α r u L atTuple t i (markNo a j) b =
      PathData.total α r t i (pathRows u L atTuple t j b) := by
  let s := univ.filter (fun o => atTuple o = b)
  rw [atSource,← sum_fiberwise s (fun o => only (u o) j)]
  refine sum_congr rfl fun v _ => ?_
  unfold pathRows
  rw [PathData.sum v α r t i _ (fun o => weights (u o) (L o) t j)]
  exact sum_congr rfl fun o ho => by rw [path_cost,(mem_filter.mp ho).2]

end Full
end
end IntervalSums.Comparison.Pivot.Band
