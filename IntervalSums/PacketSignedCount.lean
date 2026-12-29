/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketRawCompare

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Signed differences of counts and individual disagreements

The ranks below a given cut form an initial segment in each ordered
vector. Thus all changed indicators point the same way, so the count
difference and the sum of single-mark mismatch indicators agree.
-/
namespace IntervalSums.Upper.NamedKey.GridFit
open Classical Finset Anchor.Subdivision.Witness Comparison Comparison.Pivot
  Comparison.Pivot.Band
noncomputable section

variable {a : ℕ}

private theorem nesting (v w : Fin (perfect a).size → ℝ)
    (hv : ∀ i j, (perfect a).leftOf i j → v i ≤ v j)
    (hw : ∀ i j, (perfect a).leftOf i j → w i ≤ w j) (c : ℝ) :
    (∀ i, v i ≤ c → w i ≤ c) ∨ ∀ i, w i ≤ c → v i ≤ c := by
  by_cases h : ∀ i, v i ≤ c → w i ≤ c
  · exact Or.inl h
  push Not at h
  obtain ⟨i,hi,hi'⟩ := h
  refine Or.inr fun j hj => ?_
  rcases lt_trichotomy (rankEquiv (perfect a) j) (rankEquiv (perfect a) i) with h|h|h
  · exact (hv _ _ h).trans hi
  · exact (rankEquiv (perfect a)).injective h ▸ hi
  · exact (not_lt.mpr ((hw _ _ h).trans hj) hi').elim

private theorem sub_prefix (v w : Fin (perfect a).size → ℝ) (c : ℝ)
    (h : ∀ i, w i ≤ c → v i ≤ c) :
    Band.prefix v c - Band.prefix w c =
      ∑ i, if v i ≤ c ↔ w i ≤ c then (0:ℝ) else 1 := by
  rw [Band.prefix,Band.prefix,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : w i ≤ c
  · simp [hi,h i hi]
  by_cases hj : v i ≤ c <;> simp [hi,hj]

theorem prefix_exact (v w : Fin (perfect a).size → ℝ)
    (hv : ∀ i j, (perfect a).leftOf i j → v i ≤ v j)
    (hw : ∀ i j, (perfect a).leftOf i j → w i ≤ w j) (c : ℝ) :
    |(pivotCount v c : ℝ) - pivotCount w c| =
      ∑ i, if v i ≤ c ↔ w i ≤ c then (0:ℝ) else 1 := by
  rw [pivotCount_cast,pivotCount_cast]
  have hn : 0 ≤ ∑ i, if v i ≤ c ↔ w i ≤ c then (0:ℝ) else 1 :=
    sum_nonneg fun _ _ => ite_nonneg le_rfl zero_le_one
  rcases nesting v w hv hw c with h|h
  · have hs : Band.prefix w c - Band.prefix v c =
        ∑ i, if v i ≤ c ↔ w i ≤ c then (0:ℝ) else 1 := by
      rw [sub_prefix _ _ _ h]
      exact sum_congr rfl fun i _ => by simp only [iff_comm]
    rw [abs_sub_comm,hs,abs_of_nonneg hn]
  rw [sub_prefix _ _ _ h,abs_of_nonneg hn]

variable {m M : ℕ} {d : Fin (IntervalSums.Full.cap m)} {Ω : Type}

theorem Origin.positions_ordered (A : Origin M Ω d) (ω : Ω)
    (i j : Fin (perfect (m-d.val/2)).size) (hij : (perfect (m-d.val/2)).leftOf i j) :
    (A.W ω).positions i ≤ (A.W ω).positions j := by
  unfold positions
  rw [← read_value _ (A.hz ω),← read_value _ (A.hz ω)]
  exact (A.W ω).answer_sorted (A.hz ω) _ _ hij

end
end IntervalSums.Upper.NamedKey.GridFit
