/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.TreeGramCorrect

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Polynomial arithmetic bound for one Gram entry

Write n for the number of grammar states, t for the number of tuple
labels and k for the number of product states. We materialize n*k
entries per round. Each entry tests t labels, branching over at most
k² ordered pairs of automaton states. The bound also pays for a
linear scan of the preceding table at every child lookup.
-/
namespace IntervalSums.Flow.TreeGram
open Finset
variable {S T Q R : Type} (G : System S T) (A : Automaton T Q)
    [Fintype Q] [DecidableEq S] [DecidableEq Q] [Fintype T] [Fintype S]

def unaryCost (n k : ℕ) := k * (3 + 2 * (n*k))
def splitCost (n k : ℕ) := k * (k * (4 + 4 * (n*k)) + 1)
def termCost (n k : ℕ) := 1 + unaryCost n k + splitCost n k
def roundCost (n t k : ℕ) := n * k * (t * (termCost n k + 2) + 1)
def cost (d n t k : ℕ) := d * roundCost n t k + n * (unaryCost n k + 2)

local notation "n₀" => Fintype.card S
local notation "k₀" => Fintype.card Q
local notation "t₀" => Fintype.card T

theorem table_size (d : ℕ) :
    (table G A d).cells.card ≤ n₀ * k₀ := by
  cases d
  · exact Nat.zero_le _
  · simp [table,Table.write,Fintype.card_prod]

private theorem unary_le (D : Table (S × Q)) (h : D.cells.card ≤ n₀ * k₀)
    (s : S) (f : Q → ℚ) :
    (Work.sum fun i => Work.times ⟨f i,1⟩ (D.read (s,i))).ops ≤ unaryCost n₀ k₀ := by
  have he (i : Q) : (Work.times ⟨f i,1⟩ (D.read (s,i))).ops ≤ 2 + 2 * (n₀*k₀) := by
    simp only [Work.times,Table.read]
    omega
  exact (Work.sum_ops_le he).trans_eq (by unfold unaryCost; congr 1; omega)

private theorem split_le (D : Table (S × Q)) (h : D.cells.card ≤ n₀ * k₀)
    (s r : S) (f : Q → Q → ℚ) :
    (Work.sum fun i => Work.sum fun j =>
      Work.times (Work.times ⟨f i j,1⟩ (D.read (s,i))) (D.read (r,j))).ops ≤ splitCost n₀ k₀ := by
  have he (i j : Q) :
      (Work.times (Work.times ⟨f i j,1⟩ (D.read (s,i))) (D.read (r,j))).ops ≤
        3 + 4 * (n₀*k₀) := by
    simp only [Work.times,Table.read]
    omega
  refine (Work.sum_ops_le fun i => Work.sum_ops_le (he i)).trans_eq ?_
  rw [show 3 + 4 * (n₀*k₀) + 1 = 4 + 4 * (n₀*k₀) by omega]
  rfl

theorem term_ops (d : ℕ) (q : Q) (t : T) :
    (term G A (table G A d) q t).ops ≤ termCost n₀ k₀ := by
  have h := table_size G A d
  unfold term termCost
  cases G.kids t with
  | leaf => exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  | unary i =>
    exact (unary_le _ h i (A.unary t q)).trans
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  | split i j => exact (split_le _ h i j (A.split t q)).trans (Nat.le_add_left _ _)

theorem cell_ops (d : ℕ) (p : S × Q) :
    (cell G A (table G A d) p).ops ≤ t₀ * (termCost n₀ k₀ + 2) := by
  apply Work.sum_ops_le (c := termCost n₀ k₀ + 1)
  intro t
  split
  · exact Nat.succ_le_succ (term_ops G A d p.2 t)
  exact Nat.succ_le_succ (Nat.zero_le _)

theorem table_ops (d : ℕ) :
    (table G A d).ops ≤ d * roundCost n₀ t₀ k₀ := by
  induction d with
  | zero => simp [table,Table.empty]
  | succ d ih =>
    rw [table,Table.write_ops,Nat.succ_mul]
    refine Nat.add_le_add ih ?_
    simpa only [Fintype.card_prod,roundCost] using Work.sum_ops_le (cell_ops G A d)

variable [DecidablePred G.root]

theorem roots_ops (d : ℕ) :
    (roots G A (table G A d)).ops ≤ n₀ * (unaryCost n₀ k₀ + 2) := by
  apply Work.sum_ops_le (c := unaryCost n₀ k₀ + 1)
  intro s
  split
  · exact Nat.succ_le_succ (unary_le _ (table_size G A d) s A.final)
  exact Nat.succ_le_succ (Nat.zero_le _)

theorem compute_ops (d : ℕ) :
    (compute G A d).ops ≤ cost d n₀ t₀ k₀ :=
  Nat.add_le_add (table_ops G A d) (roots_ops G A d)

variable (B : Automaton T R) [Fintype R] [DecidableEq R]

theorem entry_ops :
    (entry G A B).ops ≤ cost n₀ n₀ t₀ (k₀ * Fintype.card R) := by
  rw [← Fintype.card_prod]
  exact compute_ops G (A.tensor B) n₀

end IntervalSums.Flow.TreeGram
