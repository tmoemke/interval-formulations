/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.EnumerateWord

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Cost of writing the word

The first pass through the positions tests that every letter is
present. The second pass writes the list of letters in position
order. We charge every traversal in full, including copies of the
left operands of list concatenations.
-/
namespace IntervalSums.Enumerate
open Protocol Ordinary

set_option synthInstance.maxSize 4096
set_option maxRecDepth 3000

variable {n H D m : ℕ} {S A I Z : Type}
    {P : Instance n A S I Z} {X : Fin n → A → ℕ} {δ : ℝ} {W : Decorated.Rules (Tag n m)}

private theorem letter_length (i : Fin n) (u : Move n A) :
    (letter i u).length ≤ 1 := by
  cases u <;> simp [letter]
  split <;> simp

/-- Count a move inspection, the singleton append, and the length
of every copied left sublist. -/
def collectCost (i : Fin n) : Flow.Tree (Decorated.Tuple P X δ H D W) → ℕ
  | .leaf _ => 1
  | .unary _ y => 2 + collectCost i y
  | .split _ y z => 2 + collectCost i y + collectCost i z + (collect i y).length

theorem collect_bound (i : Fin n) (t : Flow.Tree (Decorated.Tuple P X δ H D W)) :
    (collect i t).length ≤ t.nodes ∧ collectCost i t ≤ (t.nodes+1)^2 := by
  induction t with
  | leaf t => exact ⟨letter_length _ _,by simp [collectCost,Flow.Tree.nodes]⟩
  | unary t y ih =>
    simp only [collect,collectCost,List.length_append,Flow.Tree.nodes]
    constructor
    · have h := letter_length i (move (Decorated.base t))
      omega
    nlinarith [ih.2]
  | split t y z hl hr =>
    simp only [collect,collectCost,List.length_append,Flow.Tree.nodes]
    constructor
    · have h := letter_length i (move (Decorated.base t))
      omega
    nlinarith [hl.1,hl.2,hr.2]

def writeCost (t : Flow.Tree (Decorated.Tuple P X δ H D W)) :=
  2 * ∑ i : Fin n, (collectCost i t + 1)

theorem write_bound {t : Flow.Tree (Decorated.Tuple P X δ H D W)}
    (ht : (Decorated.grammar P X δ H D W).Accepted t) :
    writeCost t ≤ 2*n*(((n+1)*(H+2)+1)^2+1) := by
  rw [writeCost,mul_assoc]
  apply Nat.mul_le_mul_left
  apply le_trans (Finset.sum_le_card_nsmul _ _ (((n+1)*(H+2)+1)^2+1) ?_)
  · simp [smul_eq_mul]
  intro i _
  exact Nat.add_le_add_right ((collect_bound i t).2.trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right (Decorated.nodes_le ht) _) _)) _

theorem partial_nodes {t : Flow.Tree (Decorated.Tuple P X δ H D W)}
    {s : Decorated.State n H D S (Tag n m)}
    (ht : (Decorated.grammar P X δ H D W).Valid s t) :
    t.nodes ≤ (n+1)*(H+2) := by
  rw [← Decorated.nodes_forget]
  apply (node_rectangle (Decorated.forget_valid ht)).2.trans
  apply Nat.mul_le_mul
  · unfold State.width
    exact Nat.add_le_add_right ((Nat.sub_le _ _).trans (Nat.le_of_lt_succ s.1.hi.isLt)) _
  exact s.1.level.isLt

end IntervalSums.Enumerate
