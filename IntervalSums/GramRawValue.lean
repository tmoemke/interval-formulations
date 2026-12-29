/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramRawCount
public import IntervalSums.PacketRawPayoff

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reading a raw label on the turn grammar

The coordinate map and the two physical spans determine all constants.
The automaton is independent of the subdivision witness and the ranks.
-/
namespace IntervalSums.Signed.Gram.Raw
open Finset Flow Flow.TreeGram Flow.TreeGram.Automaton Anchor Anchor.Subdivision
  Anchor.Subdivision.Slice Comparison.Pivot.Band Upper.NamedKey.GridFit

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {n H D k : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} (t : Fin (n+1)) (h a f : ℕ)
    (F : ℕ → ℚ) (test : Guess → ℕ → ℕ → ℕ → ℚ)
    {R : RankData n H} {y : Flow.Tree (Decor P X δ H D (TurnRead.rules k))}
    (hx : (Decorated.grammar P X δ H D (TurnRead.rules k)).Accepted y)
    (hr : ∀ i, TurnRead.rank y i = R.r i)

include hx hr in
theorem machine_count (hh : h ≤ H+1) (ha : a ≤ k) (T : ℕ → ℝ)
    (ht : Separated T) {B : ℕ} {g : ℝ} {c : Cell} (x : ℝ)
    (W : Witness (coords (R.block h (R.index h t)) a T) B a (localBits B) f (perfect a).size g c)
    (he : ∀ r i j v, test r i j v = gate B a f g c r.1 r.2.1 r.2.2 x i j (T v)) :
    (machine t h a f F test).value y = F (pivotCount W.positions x) := by
  rw [machine_value t h a f F test hx hr hh ha,W.evaluate_count (coords_mono _ _ ht) x F]
  congr 1
  apply sum_congr rfl
  intro i hi
  simp only [he]
  have hw := gate_sum W (mem_range.mp hi) x
  unfold coords at hw
  rw [hw]
  split <;> simp

end IntervalSums.Signed.Gram.Raw

