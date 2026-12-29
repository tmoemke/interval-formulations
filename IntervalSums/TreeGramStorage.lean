/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.TreeGramCapacity

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Magnitudes at every round of the rational dynamic program

Partial sums are bounded over arbitrary subsets of the index set.
This makes the estimates independent of the order in which the
finite sums are executed.
-/
namespace IntervalSums.Flow.TreeGram
open Finset
variable {S T Q : Type} {D b N : ℕ} {G : System S T} {A : Automaton T Q}
    [Fintype S] [Fintype T] [Fintype Q] [DecidableEq S] [DecidableEq Q]

def Stored (C : Capacity G N) (D b : ℕ) (H : Table (S × Q)) :=
  (∀ s q, Bound D (C.size s) ((b^4)^(C.size s)) (H.read (s,q)).val) ∧
  ∀ s, ¬ Productive G s → ∀ q, (H.read (s,q)).val = 0

namespace Data
variable (h : Data G A D b) (C : Capacity G N) {H : Table (S × Q)} (hs : Stored C D b H)
include h hs

omit [Fintype S] [Fintype T] [Fintype Q] h in
theorem first_product (w : ℚ) (hw : Bound D 1 b w) (i : S) (a : Q) :
    Room D b 1 (C.size i) (w * (H.read (i,a)).val) := by
  simpa only [zero_add] using (Room.atom hw).mul (hs.1 i a)

theorem unary_sum (t : T) (q : Q) (i : S) (U : Finset Q) :
    Room D b 2 (C.size i) (∑ a ∈ U, A.unary t q a * (H.read (i,a)).val) :=
  Room.sum U _ (fun a => first_product C hs _ (h.weights.unary t q a) i a) h.width

theorem second_product (t : T) (q : Q) (i j : S) (a c : Q) :
    Room D b 1 (C.size i + C.size j)
      (A.split t q a c * (H.read (i,a)).val * (H.read (j,c)).val) :=
  (first_product C hs _ (h.weights.split t q a c) i a).mul (hs.1 j c)

theorem split_inner (t : T) (q : Q) (i j : S) (a : Q) (U : Finset Q) :
    Room D b 2 (C.size i + C.size j)
      (∑ c ∈ U, A.split t q a c * (H.read (i,a)).val * (H.read (j,c)).val) :=
  Room.sum U _ (h.second_product C hs t q i j a) h.width

theorem split_outer (t : T) (q : Q) (i j : S) (U : Finset Q) :
    Room D b 3 (C.size i + C.size j)
      (∑ a ∈ U, ∑ c, A.split t q a c * (H.read (i,a)).val * (H.read (j,c)).val) :=
  Room.sum U _ (fun a => h.split_inner C hs t q i j a univ) h.width

theorem term_room (t : T) (q : Q) :
    Room D b 3 (C.size (G.src t) - 1) (term G A H q t).val := by
  unfold term
  cases he : G.kids t with
  | leaf =>
    exact ((Room.atom (h.weights.leaf t q)).promote h.pos h.den
      (Nat.zero_le _)).mono h.one (by decide)
  | unary i =>
    simp only [Work.sum_val,Work.times]
    by_cases hi : Productive G i
    · exact ((h.unary_sum C hs t q i univ).promote h.pos h.den
      (C.unary he hi)).mono h.one (by decide)
    simp only [hs.2 i hi,mul_zero,sum_const_zero]
    exact Room.zero
  | split i j =>
    simp only [Work.sum_val,Work.times]
    by_cases hi : Productive G i
    · by_cases hj : Productive G j
      · exact (h.split_outer C hs t q i j univ).promote h.pos h.den (C.split he hi hj)
      simp only [hs.2 j hj,mul_zero,sum_const_zero]
      exact Room.zero
    simp only [hs.2 i hi,mul_zero,zero_mul,sum_const_zero]
    exact Room.zero

theorem cell_sum (s : S) (q : Q) (U : Finset T) :
    Room D b 4 (C.size s - 1) (∑ t ∈ U, if G.src t = s then (term G A H q t).val else 0) := by
  apply Room.sum _ _ _ h.labels
  intro t
  split
  · rename_i ht
    rw [← ht]
    exact h.term_room C hs t q
  exact Room.zero

theorem cell_bound (s : S) (q : Q) :
    Bound D (C.size s) ((b^4)^(C.size s)) (cell G A H (s,q)).val := by
  have he := (h.cell_sum C hs s q univ).close h.one le_rfl
  rw [Nat.sub_add_cancel (C.pos s)] at he
  rw [cell,Work.sum_val]
  refine Eq.mpr (congrArg (Bound D (C.size s) ((b^4)^(C.size s))) ?_) he
  refine sum_congr rfl fun t _ => ?_
  dsimp only
  split <;> rfl

theorem final_sum (s : S) (U : Finset Q) :
    Room D b 2 N (∑ q ∈ U, A.final q * (H.read (s,q)).val) :=
  (Room.sum U _ (fun q => first_product C hs _ (h.weights.final q) s q)
    h.width).promote h.pos h.den (C.le s)

variable [DecidablePred G.root]

theorem root_sum (U : Finset S) :
    Room D b 3 N (∑ s ∈ U, if G.root s then ∑ q, A.final q * (H.read (s,q)).val else 0) := by
  apply Room.sum _ _ _ h.states
  intro s
  split
  · exact h.final_sum C hs s univ
  exact Room.zero

theorem roots_bound :
    Bound D (N+1) ((b^4)^(N+1)) (roots G A H).val := by
  have he := (h.root_sum C hs univ).close h.one (by decide)
  rw [roots,Work.sum_val]
  refine Eq.mpr (congrArg (Bound D (N+1) ((b^4)^(N+1))) ?_) he
  refine sum_congr rfl fun s _ => ?_
  split
  · simp only [Work.sum_val,Work.times]
  rfl

omit hs [DecidablePred G.root] in
theorem stored (d : ℕ) : Stored C D b (table G A d) := by
  have hz (u : ℕ) (s : S) (hno : ¬ Productive G s) (q : Q) :
      ((table G A u).read (s,q)).val = 0 := by
    rw [table_sum]
    exact sum_eq_zero fun x hx => (hno ⟨x,((mem_forest G u s x).mp hx).1⟩).elim
  induction d with
  | zero =>
    refine ⟨?_,hz _⟩
    intro s q
    rw [table,Table.read_empty]
    exact Bound.zero
  | succ d ih =>
    refine ⟨?_,hz _⟩
    intro s q
    rw [table,Table.read_write]
    exact h.cell_bound C ih s q

omit hs in
include C in
theorem compute_bound (d : ℕ) :
    Bound D (N+1) ((b^4)^(N+1)) (compute G A d).val :=
  h.roots_bound C (h.stored C d)

end Data
end IntervalSums.Flow.TreeGram
