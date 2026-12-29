/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineDotWidth
public import IntervalSums.MachineBits
public import IntervalSums.TreeGramBits

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Dot products in the Gram recurrence

For one output cell we list the operands of its leaf, unary and binary
terms in the supplied orders of the grammar tuples and automaton states.
For a split, the first operand includes the first child product. The
second operand is the value of the second child. This is the order of
operations in `TreeGram.term`. The cost of preparing these pairs is
separate from that of the dot product.

The last reduction uses a pair per root candidate and product state.
The list is indexed by the grammar and automaton state sets alone.
The set of accepted trees occurs only in the correctness statement.
-/
namespace IntervalSums.Machine.GramDot
open Flow Flow.TreeGram
open Enumerate (Input)
open Dot (Pair dot)

private theorem sum_order {α : Type} [Fintype α] (order : Input α) (f : α → ℚ) :
    (order.data.map f).sum = ∑ x, f x := by
  classical
  have he : order.data.toFinset = Finset.univ := by
    ext x
    simp [order.complete]
  rw [← List.sum_toFinset f order.nodup, he]

theorem dot_map {α : Type} [Fintype α] (order : Input α) (f : α → Pair) :
    dot (order.data.map f) = ∑ x, (f x).1 * (f x).2 := by
  rw [dot,List.map_map]
  exact sum_order order _

private theorem sum_rows {α : Type} (as : List α) (f : α → List Pair) :
    dot (as.flatMap f) = (as.map fun a => dot (f a)).sum := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [List.flatMap_cons, List.map_cons,List.sum_cons,← ih]
    simp only [dot,List.map_append,List.sum_append]

theorem dot_rows {α : Type} [Fintype α] (order : Input α) (f : α → List Pair) :
    dot (order.data.flatMap f) = ∑ a, dot (f a) := by
  rw [sum_rows, sum_order order]

variable {S T Q R : Type} (G : System S T) (A : Automaton T Q)
    [Fintype S] [Fintype T] [Fintype Q] [DecidableEq S] [DecidableEq Q]

def termPairs (qs : Input Q) (D : Table (S × Q)) (q : Q) (t : T) : List Pair :=
  match G.kids t with
  | .leaf => [(A.leaf t q,1)]
  | .unary i => qs.data.map fun a => (A.unary t q a, (D.read (i,a)).val)
  | .split i j => qs.data.flatMap fun a => qs.data.map fun b =>
      (A.split t q a b * (D.read (i,a)).val, (D.read (j,b)).val)

omit [Fintype S] [Fintype T] in
theorem term_dot (qs : Input Q) (D : Table (S × Q)) (q : Q) (t : T) :
    dot (termPairs G A qs D q t) = (term G A D q t).val := by
  rw [termPairs,term]
  cases G.kids t with
  | leaf => simp [dot]
  | unary i => simp only [dot_map,Work.sum_val,Work.times]
  | split i j => simp only [dot_rows,dot_map,Work.sum_val,Work.times]

def cellPairs (ts : Input T) (qs : Input Q) (d : ℕ) (s : S) (q : Q) : List Pair :=
  ts.data.flatMap fun t =>
    if G.src t = s then termPairs G A qs (table G A d) q t else []

/-- A cell of the next round from the previous materialized round. -/
theorem cell_dot (ts : Input T) (qs : Input Q) (d : ℕ) (s : S) (q : Q) :
    dot (cellPairs G A ts qs d s q) = ((table G A (d+1)).read (s,q)).val := by
  rw [cellPairs,dot_rows,table,Table.read_write,cell,Work.sum_val]
  apply Finset.sum_congr rfl
  intro t _
  dsimp only
  split
  · exact term_dot G A qs _ q t
  rfl

variable [DecidablePred G.root]

def rootPairs (ss : Input S) (qs : Input Q) (d : ℕ) : List Pair :=
  ss.data.flatMap fun s => qs.data.map fun q =>
    (if G.root s then A.final q else 0, ((table G A d).read (s,q)).val)

theorem roots_dot (ss : Input S) (qs : Input Q) (d : ℕ) :
    dot (rootPairs G A ss qs d) = (compute G A d).val := by
  rw [rootPairs,dot_rows,compute]
  dsimp only [roots]
  rw [Work.sum_val]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : G.root s <;> simp [h,dot_map,Work.sum_val,Work.times]

variable (B : Automaton T R) [Fintype R] [DecidableEq R]

def entryPairs (ss : Input S) (qs : Input (Q × R)) : List Pair :=
  rootPairs G (A.tensor B) ss qs (Fintype.card S)

/-- The specification is a sum over trees. Neither the input nor the
control needs an enumeration of these trees. -/
theorem entry_dot [Fintype {x : Flow.Tree T // G.Accepted x}]
    (ss : Input S) (qs : Input (Q × R)) :
    dot (entryPairs G A B ss qs) =
      ∑ x : {x : Flow.Tree T // G.Accepted x}, A.value x.val * B.value x.val := by
  rw [entryPairs, roots_dot, ← entry_correct]
  rfl

section Sizes

private theorem rows_length {α β : Type} (as : List α) (f : α → List β)
    {k : ℕ} (h : ∀ a, (f a).length ≤ k) :
    (as.flatMap f).length ≤ as.length*k := by
  induction as with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm _ k]
    exact Nat.add_le_add (h a) ih

def pairBound (n : ℕ) := 1 + n + n*n

omit [Fintype Q] [Fintype S] [Fintype T] [DecidablePred G.root] in
theorem term_length (qs : Input Q) (D : Table (S × Q)) (q : Q) (t : T) :
    (termPairs G A qs D q t).length ≤ pairBound qs.data.length := by
  rw [termPairs,pairBound]
  cases G.kids t with
  | leaf => simp; omega
  | unary i => rw [List.length_map]; omega
  | split i j =>
    apply le_trans _ (Nat.le_add_left _ _)
    apply rows_length
    intro a
    rw [List.length_map]

omit [DecidablePred G.root] in
theorem cell_length (ts : Input T) (qs : Input Q) (d : ℕ) (s : S) (q : Q) :
    (cellPairs G A ts qs d s q).length ≤ ts.data.length * pairBound qs.data.length := by
  apply rows_length
  intro t
  split
  · exact term_length G A qs _ q t
  exact Nat.zero_le _

theorem entry_length (ss : Input S) (qs : Input (Q × R)) :
    (entryPairs G A B ss qs).length ≤ ss.data.length * qs.data.length := by
  apply rows_length
  intro s
  rw [List.length_map]

def bound (w k : ℕ) := k*(8*w+15)+1

theorem input_bound (ps : List Pair) {w k : ℕ} (hk : ps.length ≤ k)
    (hw : ∀ p ∈ ps, Fits w p.1 ∧ Fits w p.2) :
    (Dot.input ps).length ≤ bound w k := by
  rw [Dot.input_codec, bound]
  have h (p : Pair) (hp : p ∈ ps) :
      ((Codec.rat.prod Codec.rat).encode p).length ≤ 8*w+14 := by
    have hl := fits_length (hw p hp).1
    have hr := fits_length (hw p hp).2
    change (ratField p.1 ++ ratField p.2).length ≤ _
    rw [List.length_append]
    omega
  exact ((Codec.rat.prod Codec.rat).length_list_le ps h).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hk) _)

variable {D b N r : ℕ}

theorem cell_input (hA : Data G A D b) (hB : Data G B D b) (C : Capacity G N)
    (hr : b ≤ 2^r) (ts : Input T) (qs : Input (Q × R)) (d : ℕ) (s : S) (q : Q × R) :
    (Dot.input (cellPairs G (A.tensor B) ts qs d s q)).length ≤
      bound (8*r*(N+1)) (ts.data.length * pairBound qs.data.length) := by
  apply input_bound _ (cell_length ..)
  intro p hp
  obtain ⟨t,_,ht⟩ := List.mem_flatMap.mp hp
  have hf {x : ℚ} (h : Intermediate G (A.tensor B) d x) :=
    entry_intermediate_fits hA hB C hr d h
  split at ht
  · rw [termPairs] at ht
    cases he : G.kids t with
    | leaf =>
      rw [he,List.mem_singleton] at ht
      subst p
      refine ⟨hf (.coefficient (.leaf ..)), ?_⟩
      simp [Fits]
      exact Nat.pow_pos (by decide)
    | unary i =>
      rw [he] at ht
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp ht
      exact ⟨hf (.coefficient (.unary ..)),hf (.read _)⟩
    | split i j =>
      rw [he] at ht
      obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp ht
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp ha
      exact ⟨hf (.product (.split ..) i a), hf (.read _)⟩
  contradiction

theorem entry_input (hA : Data G A D b) (hB : Data G B D b) (C : Capacity G N)
    (hr : b ≤ 2^r) (ss : Input S) (qs : Input (Q × R)) :
    (Dot.input (entryPairs G A B ss qs)).length ≤
      bound (8*r*(N+1)) (ss.data.length * qs.data.length) := by
  apply input_bound _ (entry_length ..)
  intro p hp
  obtain ⟨s,_,hs⟩ := List.mem_flatMap.mp hp
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hs
  have hf {x : ℚ} (h : Intermediate G (A.tensor B) (Fintype.card S) x) :=
    entry_intermediate_fits hA hB C hr (Fintype.card S) h
  refine ⟨?_,hf (.read (s,q))⟩
  dsimp only
  split
  · exact hf (.coefficient (.final q))
  exact hf .zero

end Sizes
end IntervalSums.Machine.GramDot
