/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramGate
public import IntervalSums.GramSliceMark
public import IntervalSums.GramMany

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# An automaton for a function of one raw label

Each summand uses three states independently of the number of mark
comparisons. The index of the summand consists of one pivot, one
dyadic path, and two subsets of the mark indices.
-/
namespace IntervalSums.Signed.Gram.Raw
open Finset Flow Flow.TreeGram Flow.TreeGram.Automaton Anchor Anchor.Subdivision
  Anchor.Subdivision.Slice Comparison.Pivot.Band Upper.NamedKey.GridFit

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

abbrev Guess := List Bool × Finset ℕ × Finset ℕ
abbrev State (a f : ℕ) := Unit ⊕ Σ _ : Fin (perfect a).size,
  Σ _ : ↥(options (perfect a).size f), SliceState

theorem states (a f : ℕ) : Fintype.card (State a f) ≤
    1 + 2^a * (((f+2)*2^(f+1) * (2^(2^a) * 2^(2^a))) * 3) := by
  have hn : (perfect a).size ≤ 2^a := by rw [perfect_size]; exact Nat.sub_le _ _
  have hc := options_card (perfect a).size f
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  have hr := hc.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hp hp))
  simp only [State,Fintype.card_sum,Fintype.card_unit,Fintype.card_sigma,
    sum_const,card_univ,Fintype.card_fin,Fintype.card_coe,smul_eq_mul,slice_card]
  exact Nat.add_le_add_left (Nat.mul_le_mul hn (Nat.mul_le_mul_right _ hr)) _

variable {n H D k : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} (t : Fin (n+1)) (h a f : ℕ)
    (F : ℕ → ℚ) (test : Guess → ℕ → ℕ → ℕ → ℚ)

local notation "T" => Decor P X δ H D (TurnRead.rules k)

def machine : Automaton T (State a f) :=
  (constant (F 0)).plus (sumOf fun i : Fin (perfect a).size =>
    (sumOf fun r : ↥(options (perfect a).size f) =>
      markBatch t h (range (perfect a).size) (fun _ => a) (fun j => j+1)
        (test r.val i.val)).scale (F (i.val+1) - F i.val))

variable {R : RankData n H} {y : Flow.Tree (Decor P X δ H D (TurnRead.rules k))}
    (hx : (Decorated.grammar P X δ H D (TurnRead.rules k)).Accepted y)
    (hr : ∀ i, TurnRead.rank y i = R.r i)

include hx hr in
theorem machine_value (hh : h ≤ H+1) (ha : a ≤ k) :
    (machine t h a f F test).value y =
      F 0 + ∑ i ∈ range (perfect a).size, (F (i+1)-F i) *
        ∑ r ∈ options (perfect a).size f, ∏ j ∈ range (perfect a).size,
          test r i j ((R.block h (R.index h t)).mark (2^a) (j+1)) := by
  rw [machine,plus_value,constant_value,sumOf_value,← Fin.sum_univ_eq_sum_range]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [scale_value,sumOf_value]
  congr 1
  rw [← sum_attach (options (perfect a).size f)]
  refine sum_congr rfl fun r _ => ?_
  apply markBatch_value _ _ hx hr _ _ _ _ hh (fun _ _ => ha)
  intro j hj
  rw [mem_range,perfect_size] at hj
  omega

end IntervalSums.Signed.Gram.Raw

