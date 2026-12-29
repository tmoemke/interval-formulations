/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.OneMarkTest

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The scalar carried along a pivot path

The coefficients below depend on a single retained descriptor. If two
sources differ elsewhere, their records for this path can be added
before evaluating the test. The argument uses only conservation of
entries that fit the one-mark budget.
-/
namespace IntervalSums.Comparison.Pivot.Band
open Classical Finset Batch Anchor.Search Requests Flow Flow.Transcript Adaptive
  Anchor Subdivision Subdivision.Witness CrossBudget
noncomputable section

variable {a D d f U : ℕ} {hU : 0 < U} {c : Anchor.Cell} {C I : Type} [Fintype I]

abbrev PathData (a D d f : ℕ) (c : Anchor.Cell) (j : Fin (perfect a).size) :=
  (profile a D d f c).Descriptor (admitPaths a D d f c) {j}

def Full.only (u : Full a D d f c) (j : Fin (perfect a).size) : PathData a D d f c j :=
  (profile a D d f c).forget (admitPaths a D d f c) (subset_univ {j}) u

namespace PathData
variable {j : Fin (perfect a).size} (v : PathData a D d f c j)
    (α r : I → ℝ) (t : Seed U hU) (i : I)

def position (y : Number d) :=
  let G := profile a D d f c
  G.V (G.name (admitPaths a D d f c) {j} v j) y

def rule := policy α r a D d f c {j} v

abbrev Transcript (a U : ℕ) := Replies (perfect a).size (walks 1 a) U

def records := good t (one_mark_scale a) (K := {j}) (by simp) (rule v α r)

def entry (z : Transcript a U) :=
  stableRecord t (one_mark_scale a) (K := {j}) (by simp) (rule v α r) z

def indicator (y : Number d) (z : Transcript a U) : ℝ :=
  if position v y ≤ r i ↔ proxy (perfect a) (rule v α r) t (perfect a).size z j ≤ r i
  then 0 else 1

abbrev Weights (a d U : ℕ) := Number d → Stable.Entry (perfect a).size (steps U) → ℝ

def cost (w : Weights a d U) :=
  ∑ y, ∑ z ∈ records v α r t, w y (entry v α r t z) * indicator v α r t i y z

theorem monotone {w w' : Weights a d U}
    (h : ∀ y, ∀ e ∈ Stable.visible (perfect a) 1 a U {j}, w y e ≤ w' y e) :
    cost v α r t i w ≤ cost v α r t i w' := by
  refine sum_le_sum fun y _ => sum_le_sum fun z _ =>
    mul_le_mul_of_nonneg_right (h y _ (stable_visible ..)) ?_
  unfold indicator
  split <;> norm_num

theorem sum {J : Type} (s : Finset J) (w : J → Weights a d U) :
    cost v α r t i (fun y e => ∑ j ∈ s, w j y e) = ∑ j ∈ s, cost v α r t i (w j) := by
  unfold cost
  simp_rw [sum_mul]
  rw [sum_comm (s := s)]
  exact sum_congr rfl fun y _ => sum_comm

theorem conserved {J S : Type} [Fintype J] [DecidableEq S] (G : System S J) (s : S)
    (w : J → Weights a d U)
    (h : ∀ y, ∀ e ∈ Stable.visible (perfect a) 1 a U {j},
      Conserved G s (fun b => w b y e)) :
    Conserved G s (fun b => cost v α r t i (w b)) := by
  have he (b) : cost v α r t i (w b) =
      ∑ p : Number d × ↥(records v α r t), w b p.1 (entry v α r t p.2.val) *
        indicator v α r t i p.1 p.2.val := by
    rw [cost,Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ => sum_subtype _ (p := fun z => z ∈ records v α r t)
      (fun _ => Iff.rfl) _
  simp_rw [he]
  exact combine (D := Number d × ↥(records v α r t)) (fun p b => w b p.1 (entry v α r t p.2.val))
    (fun p => indicator v α r t i p.1 p.2.val) (fun p => h p.1 _ (stable_visible ..))

end PathData

namespace Full
variable (u : Full a D d f c) (α r : I → ℝ) (L : Tables u C U hU) (t : Seed U hU)

def weights (j : Fin (perfect a).size) : PathData.Weights a d U :=
  fun y e => (L t).W.mass ((L t).single j y (Stable.trim (walks (2^a) 0) e))

theorem path_cost (i : I) (j : Fin (perfect a).size) :
    testMass u α r L t i (markNo a j) =
      PathData.cost (only u j) α r t i (weights u L t j) := by
  rw [one_mark,PathData.cost]
  have he (y) : rawPosition u j y = PathData.position (only u j) y := by
    unfold rawPosition names
    rw [(profile a D d f c).name_forget (admitPaths a D d f c) (subset_univ {j})
      u j ((perfect a).subset_kept {j} (mem_singleton_self j))]
    rfl
  simp only [event,he]
  rfl

end Full
end
end IntervalSums.Comparison.Pivot.Band
