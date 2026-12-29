/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.TreeGramTable
public import IntervalSums.TreeGramLanguage

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Correctness of the tree Gram calculation

After round d each table entry sums all runs at a fixed state on
valid trees of depth strictly less than d. For a binary tuple the two
child trees are chosen independently. The product of their two totals
therefore counts all ordered pairs, including repeated children.
-/
namespace IntervalSums.Flow.TreeGram
open Finset
variable {S T Q R : Type} (G : System S T) (A : Automaton T Q)
    [Fintype Q] [DecidableEq S] [DecidableEq Q]

theorem term_sum (D : Table (S × Q)) (X : S → Finset (Tree T))
    (h : ∀ s q, (D.read (s,q)).val = ∑ x ∈ X s, A.run x q)
    (q : Q) (t : T) :
    (term G A D q t).val = ∑ x ∈ extensions X t (G.kids t), A.run x q := by
  rw [term]
  cases G.kids t with
  | leaf => simp [extensions,Automaton.run]
  | unary s =>
    rw [extensions,sum_map,Work.sum_val]
    simp only [Work.times,h,mul_sum,Automaton.run]
    exact sum_comm
  | split s r =>
    rw [extensions,sum_map]
    let f (a b : Q) (p : Tree T × Tree T) :=
      A.split t q a b * A.run p.1 a * A.run p.2 b
    have hh (a b : Q) : A.split t q a b * (∑ x ∈ X s, A.run x a) *
        (∑ y ∈ X r, A.run y b) = ∑ p ∈ X s ×ˢ X r, f a b p := by
      rw [mul_sum (a := A.split t q a b),sum_mul_sum,sum_product]
    simp only [Work.sum_val,Work.times,h,hh,Automaton.run]
    simp_rw [fun a => sum_comm (s := (univ : Finset Q)) (t := X s ×ˢ X r) (f := f a)]
    exact sum_comm

variable [Fintype T] [Fintype S]

theorem table_sum (d : ℕ) (s : S) (q : Q) :
    ((table G A d).read (s,q)).val = ∑ x ∈ forest G d s, A.run x q := by
  induction d generalizing s q with
  | zero => rw [table,Table.read_empty,forest,sum_empty]
  | succ d ih =>
    rw [table,Table.read_write,cell,Work.sum_val,forest_sum,sum_filter]
    refine sum_congr rfl fun t _ => ?_
    dsimp only
    split
    · exact term_sum G A _ _ ih q t
    rfl

variable [DecidablePred G.root]

theorem compute_correct :
    (compute G A (Fintype.card S)).val = ∑ x ∈ legal G, A.value x := by
  rw [compute,legal_sum,sum_filter]
  dsimp only [roots]
  rw [Work.sum_val]
  refine sum_congr rfl fun s _ => ?_
  split
  · simp only [Work.sum_val,Work.times,table_sum,mul_sum,Automaton.value]
    exact sum_comm
  rfl

variable (B : Automaton T R) [Fintype R] [DecidableEq R]

theorem entry_legal :
    (entry G A B).val = ∑ x ∈ legal G, A.value x * B.value x := by
  rw [entry,compute_correct]
  exact sum_congr rfl fun x _ => A.tensor_value B x

/-- The instance on accepted trees is only used on the specification
side. One can use `letI := acceptedFintype G` if needed. -/
theorem entry_correct [Fintype {x : Tree T // G.Accepted x}] :
    (entry G A B).val =
      ∑ x : {x : Tree T // G.Accepted x}, A.value x.val * B.value x.val := by
  rw [entry_legal]
  exact sum_subtype (legal G) (mem_legal G) (fun x => A.value x * B.value x)

end IntervalSums.Flow.TreeGram
