/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramSeekBatch
public import IntervalSums.GramLocation
public import IntervalSums.GramRationalRow

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Executable mark tests for the physical layers

A location specifies a height, one physical cut and an optional side.
Heights above the grammar root are clipped, with mark indices rescaled.
On either side the search runs to the adjacent occupied block.
-/
namespace IntervalSums.Signed.Gram
open Finset Flow Flow.TreeGram Flow.TreeGram.Automaton Decorated
  Comparison.Pivot.Band Anchor.Subdivision

structure BlockPlan (n : ℕ) where
  cut : Fin (n+1)
  height : ℕ
  side : Option Bool

namespace BlockPlan
variable {n H E k : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} (p : BlockPlan n) (a : ℕ)
    (f : ℕ → ℕ → ℚ)

local notation "TreeLabel" => Decor P X δ H E (TurnRead.rules k)

def batch : Test TreeLabel :=
  match p.side with
  | none => test (markBatch p.cut (min p.height (H+1)) (range (perfect a).size)
      (fun _ => a) (fun i => min ((i+1)*2^(p.height-(H+1))) (2^a)) f)
  | some right => test (nearBatch p.cut p.height right (range (perfect a).size)
      (fun _ => a) (fun i => i+1) f)

local notation "run" => p.batch (P := P) (X := X) (δ := δ) (H := H) (E := E) (k := k) a f

theorem batch_bits (hf : ∀ i j, Bit (f i j)) : Bits (run).read := by
  unfold batch
  split
  · exact Bits.markBatch _ _ _ _ _ (fun i _ => hf i)
  exact nearBatch_bits _ _ _ _ _ _ _ (fun i _ => hf i)

theorem batch_states : (run).states ≤ 4 := by
  unfold batch
  split
  · exact slice_card.le.trans (by decide)
  change Fintype.card SeekState ≤ 4
  simp [SeekState]

variable {x : Flow.Tree (Decor P X δ H E (TurnRead.rules k))} {R : RankData n H}
    (hx : (grammar P X δ H E (TurnRead.rules k)).Accepted x)
    (hr : ∀ i, TurnRead.rank x i = R.r i)

include hx hr in
theorem batch_value (hk : a ≤ k) {j : ℕ} (hj : j ∈ R.occupied p.height)
    (hp : RankData.Cuts.Nearby p.side (R.index p.height p.cut) j) :
    (p.batch a f).eval x =
      ∏ i ∈ range (perfect a).size, f i ((R.block p.height j).mark (2^a) (i+1)) := by
  have hi (i : ℕ) (h : i ∈ range (perfect a).size) : i+1 ≤ 2^a := by
    rw [perfect_size] at h
    have := mem_range.mp h
    omega
  unfold batch
  cases hs : p.side with
  | none =>
    rw [hs] at hp
    change j = _ at hp
    subst j
    refine (markBatch_value _ _ hx hr _ (fun _ => a)
      (fun i => RankData.clipped H p.height a (i+1)) f (min_le_right ..)
      (fun _ _ => hk) (fun _ _ => min_le_right ..)).trans ?_
    exact prod_congr rfl fun i h => congrArg (f i) (R.mark_clipped _ _ _ (hi _ h) p.cut).symm
  | some right =>
    rw [hs] at hp
    exact nearBatch_value _ _ right _ _ _ _ hx hr hj hp (fun _ _ => hk) hi

end BlockPlan
end IntervalSums.Signed.Gram
