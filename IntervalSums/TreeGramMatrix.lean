/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.TreeGram

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Cost of the full Gram matrix with varying state spaces

An entry is the rational value computed by the two coordinate
automata. The matrix can also be materialized once in a table whose
entries are shared by all later row lookups.
-/
namespace IntervalSums.Flow.TreeGram
open Finset
variable {S T L : Type} [Fintype S] [Fintype T] [DecidableEq S]
    (G : System S T) [DecidablePred G.root]
    {Q : L → Type} [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]
    (A : ∀ i, Automaton T (Q i)) [Fintype L]

theorem cost_mono {d n t k l : ℕ} (h : k ≤ l) : cost d n t k ≤ cost d n t l := by
  unfold cost roundCost termCost unaryCost splitCost
  gcongr

def allOps : ℕ := ∑ i, ∑ j, (entry G (A i) (A j)).ops

theorem allOps_le {k : ℕ} (hk : ∀ i, Fintype.card (Q i) ≤ k) :
    allOps G A ≤ (Fintype.card L)^2 *
      cost (Fintype.card S) (Fintype.card S) (Fintype.card T) (k^2) := by
  let c := cost (Fintype.card S) (Fintype.card S) (Fintype.card T) (k^2)
  refine le_trans (b := ∑ _ : L, ∑ _ : L, c) ?_ ?_
  · refine sum_le_sum fun i _ => sum_le_sum fun j _ => (entry_ops G (A i) (A j)).trans ?_
    exact cost_mono ((Nat.mul_le_mul (hk i) (hk j)).trans_eq (pow_two k).symm)
  simp only [c,sum_const,card_univ,smul_eq_mul,← mul_assoc,← pow_two,le_refl]

def matrix : Table (L × L) := Table.write 0 (fun p => entry G (A p.1) (A p.2))

theorem matrix_get [DecidableEq L] (i j : L) :
    ((matrix G A).read (i,j)).val = (entry G (A i) (A j)).val :=
  Table.read_write _ _ _

theorem matrix_correct [DecidableEq L] [Fintype {x : Tree T // G.Accepted x}] (i j : L) :
    ((matrix G A).read (i,j)).val =
      ∑ x : {x : Tree T // G.Accepted x}, (A i).value x.val * (A j).value x.val :=
  (matrix_get G A i j).trans (entry_correct G (A i) (A j))

theorem matrix_ops {k : ℕ} (hk : ∀ i, Fintype.card (Q i) ≤ k) :
    (matrix G A).ops ≤ (Fintype.card L)^2 *
      (cost (Fintype.card S) (Fintype.card S) (Fintype.card T) (k^2) + 1) := by
  rw [matrix,Table.write_ops,zero_add,Work.sum_ops,Fintype.sum_prod_type,
    Fintype.card_prod,Nat.mul_succ,← pow_two]
  exact Nat.add_le_add_right (allOps_le G A hk) _

end IntervalSums.Flow.TreeGram
