/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Rounding
public import IntervalSums.ListCode
public import IntervalSums.ListBudget
public import IntervalSums.Full

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Bits for one family of ordered lists

We count the contents of lists of prescribed lengths. Fix one of the
constantly many candidate groups at each depth and distance. There are
`k` possible ancestors above the block. Inside the block the depth goes
from zero through the binary logarithm of its resolution. This count
excludes headers, the chosen pattern and the ordinary tree data.
-/
namespace IntervalSums.Storage
open Finset ListCode

def bits (m k i : ℕ) : ℕ := capacity m k i * (5 + 6*k + 2*i)

/-- The mark verification bound supplies exactly the hypothesis for the
ordered-list code at each descendant of a block. -/
theorem pending_lists (B : Marks.Block) {a w i : ℕ} (ha : B.origin ≤ a)
    (hw : 0 < w) (hi : B.width = 2^i * w) (m k : ℕ) :
    Fintype.card (Lists (B.pending (Full.resolution m k) a w).card (cells m k)) ≤
      2 ^ bits m k i := by
  apply card_bound
  exact B.pending_card_le (by unfold Full.resolution; positivity) ha hw hi

theorem grid_count (m k : ℕ) :
    2 * Rounding.cells ((2:ℝ)^m) k = cells m k := by
  have he : (2:ℝ)^m * (k+1)^2 = ((2^m * (k+1)^2 : ℕ) : ℝ) := by push_cast; rfl
  rw [Rounding.cells, he, Nat.ceil_natCast]
  rfl

open Classical in
def choices (m k s : ℕ) := Fintype.card (Lists s (cells m k))

/-- The factor indexed by `k` counts all pre-block lists and, at each
depth in the block, a list of the length prescribed by the turns. -/
def familySizeAt (m k : ℕ) (s : ℕ → ℕ) : ℕ :=
  choices m k (Full.resolution m k + 1) ^ k *
    ∏ i ∈ range (m - k/2 + 1), choices m k (s i)

/-- Apply the product bound directly to the pending mark sets. -/
theorem pending_family (m : ℕ) (B : ℕ → Marks.Block) (a w : ℕ → ℕ → ℕ)
    (desc : ∀ k < Full.cap m, ∀ i ≤ m - k/2, (B k).origin ≤ a k i ∧
      0 < w k i ∧ (B k).width = 2^i * w k i) :
    (∏ k ∈ range (Full.cap m), familySizeAt m k (fun i =>
      ((B k).pending (Full.resolution m k) (a k i) (w k i)).card)) ≤ 2 ^ (574 * 2^m) := by
  apply ListCode.product_bound m (fun k i =>
    ((B k).pending (Full.resolution m k) (a k i) (w k i)).card)
  intro k hk i hi
  obtain ⟨hl, hw, he⟩ := desc k hk i hi
  exact (B k).pending_card_le (by unfold Full.resolution; positivity) hl hw he

/-- An ordered selection of mark indices gives an ordered list of actual cell
indices. Any monotone coordinate works, including the weighted coordinate. -/
theorem ordered_cells (m k : ℕ) (B : Marks.Block) {l r : ℕ}
    (hl : l ≤ B.lo) (hr : B.hi ≤ r) (T : ℕ → ℝ) (ht : Monotone T) (ht₀ : 0 ≤ T l)
    {s : ℕ} (indices : Fin s → ℕ) (hi : Monotone indices) :
    let g := Grid.width (T (r+1) - T l)
    let o := Grid.origin g (T l)
    let R := Rounding.cells ((2:ℝ)^m) k
    ∃ v : Lists s (cells m k), ∀ j,
      (v.val j).val = Grid.cell o (g/R) (T (B.mark (Full.resolution m k) (indices j))) := by
  intro g o R
  let f (j : Fin s) := B.mark (Full.resolution m k) (indices j)
  have hg : 0 < g := Grid.width_pos _
  have hR : 0 < R := Nat.ceil_pos.mpr (by positivity)
  have hv (j : Fin s) : Grid.cell o (g/R) (T (f j)) < cells m k := by
    obtain ⟨h₁,h₂⟩ := B.mark_bounds (Full.resolution m k) (indices j)
    rw [← grid_count]
    have he : T (f j) - T l ≤ g :=
      ((sub_le_sub_iff_right (T l)).mpr (ht (h₂.trans (Nat.succ_le_succ hr)))).trans
        (Grid.span_le_width _)
    exact Grid.cell_lt ht₀ (ht (hl.trans h₁)) he hg hR
  refine ⟨⟨fun j => ⟨_, hv j⟩, ?_⟩, fun _ => rfl⟩
  intro i j hij
  apply Fin.le_def.mpr
  exact Grid.cell_mono o (div_pos hg (Nat.cast_pos.mpr hR))
    (ht (B.mark_mono (by unfold Full.resolution; positivity) (hi hij)))

end IntervalSums.Storage
