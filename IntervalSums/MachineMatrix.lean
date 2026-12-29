/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineQuery
public import IntervalSums.MachineBits
public import IntervalSums.TreeGramBits

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reading exact Gram entries on four binary stacks

The input here is an already materialized dense matrix, with one rational
field per coefficient and explicit row and column orders. The time bound
includes skipping the preceding rows and columns. It does not charge for
computing the matrix from its grammar.
-/

namespace IntervalSums.Machine.Lookup

open Fields

variable {ι κ : Type}

private theorem split_map (f : ι → κ) (as : List ι) (i : Fin as.length) :
    as.map f = ((as.take i.val).map f) ++
      f (as.get i) :: ((as.drop (i.val+1)).map f) := by
  have h := List.take_append_drop (i.val+1) as
  rw [List.take_succ_eq_append_getElem i.isLt, List.append_assoc,
    List.singleton_append] at h
  have e := congrArg (List.map f) h.symm
  rwa [List.map_append, List.map_cons] at e

/-- Here `t` is the exact step count and `tail` is the unconsumed portion
of the matrix. The two surrounding suffixes are arbitrary. -/
theorem matrix (rs : List ι) (cs : List κ) (M : ι → κ → ℚ)
    (i : Fin rs.length) (j : Fin cs.length) (xs ys : Tape) :
    ∃ t ≤ 6 * (matrixTape rs cs M).length, ∃ tail : Tape,
      tail.length ≤ (matrixTape rs cs M).length ∧ machine.Halts t
        (clean .outer (matrixTape rs cs M ++ xs) (unary i ++ (unary j ++ ys)))
        (clean (.sub .fetch .done) (tail ++ xs) (ratField (M (rs.get i) (cs.get j)) ++ ys)) := by
  let f := fun a => cs.map (M a)
  let above := (rs.take i.val).map f
  let below := (rs.drop (i.val+1)).map f
  let left := (cs.take j.val).map (M (rs.get i))
  let right := (cs.drop (j.val+1)).map (M (rs.get i))
  have hi : above.length = i.val := by
    rw [show above = (rs.take i.val).map f from rfl, List.length_map,
      List.length_take_of_le i.isLt.le]
  have hj : left.length = j.val := by
    rw [show left = (cs.take j.val).map (M (rs.get i)) from rfl, List.length_map,
      List.length_take_of_le j.isLt.le]
  have hs : rs.map f = above ++ (left ++ M (rs.get i) (cs.get j) :: right) :: below := by
    rw [split_map f rs i]
    exact congrArg (fun r => above ++ r :: below) (split_map (M (rs.get i)) cs j)
  have he : matrixTape rs cs M =
      encoded (above ++ (left ++ M (rs.get i) (cs.get j) :: right) :: below) :=
    congrArg Codec.rat.list.list.encode hs
  rw [he]
  obtain ⟨t, ht, h⟩ := lookup above left (M (rs.get i) (cs.get j)) right below xs ys
  rw [hi, hj, ← List.append_assoc (cells right)] at h
  refine ⟨t, ht, cells right ++ rows below, ?_, h⟩
  let x := M (rs.get i) (cs.get j)
  let r := left ++ x :: right
  change _ ≤ (unary (above ++ r :: below).length ++ (above ++ r :: below).flatMap row).length
  rw [List.flatMap_append, List.flatMap_cons, show row r = unary r.length ++ cells r from rfl,
    show cells r = cells left ++ (ratField x ++ cells right) from
      by simp [cells,r]]
  change (cells right ++ rows below).length ≤ (unary (above ++ r :: below).length ++
    (rows above ++ ((unary r.length ++ (cells left ++ (ratField x ++ cells right))) ++
      rows below))).length
  simp only [List.length_append]
  omega

/-- Single input and single output, with linear tape time and space. -/
theorem matrix_query (rs : List ι) (cs : List κ) (M : ι → κ → ℚ)
    (i : Fin rs.length) (j : Fin cs.length) :
    Query.Computes (Query.input i j (matrixTape rs cs M))
      (ratField (M (rs.get i) (cs.get j))) := by
  obtain ⟨t, ht, tail, hl, h⟩ := matrix rs cs M i j [] []
  simp only [List.append_nil] at h
  exact Query.computes ht hl h

section Gram
open Flow Flow.TreeGram

variable {S T L : Type} [Fintype S] [Fintype T] [DecidableEq S]
    (G : System S T) [DecidablePred G.root]
    {Q : L → Type} [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]
    (A : ∀ i, Automaton T (Q i)) [Fintype L] [DecidableEq L]

/-- Every in-range read returns the field of the actual inner product of
the two automata over accepted trees. The number of trees is absent from
the bound. One finite control works for all dimensions and widths. -/
theorem gram [Fintype {x : Flow.Tree T // G.Accepted x}] {w : ℕ} (keys : List L)
    (hf : ∀ a b, Fits w (entry G (A a) (A b)).val)
    (i j : Fin keys.length) (xs ys : Tape) :
    ∃ t ≤ 6 * (keys.length * (keys.length * (4*w+8) + 2) + 1), ∃ tail : Tape,
      machine.Halts t
        (clean .outer (gramTape G A keys ++ xs) (unary i ++ (unary j ++ ys)))
        (clean (.sub .fetch .done) (tail ++ xs)
          (ratField (∑ x : {x : Flow.Tree T // G.Accepted x},
            (A (keys.get i)).value x.val * (A (keys.get j)).value x.val) ++ ys)) := by
  obtain ⟨t, ht, tail, _, h⟩ := matrix keys keys
    (fun a b => ((Flow.TreeGram.matrix G A).read (a,b)).val) i j xs ys
  rw [matrix_correct] at h
  exact ⟨t, ht.trans (Nat.mul_le_mul_left 6 (length_gramTape G A keys hf)), tail, h⟩

open Multitape

/-- On the compiled Turing machine, each of the four heads scans a single
bit or a blank. The same coefficient and untouched suffixes are obtained
in at most twelve transitions per bit of the dense input bound. -/
theorem gram_tapes [Fintype {x : Flow.Tree T // G.Accepted x}] {w : ℕ} (keys : List L)
    (hf : ∀ a b, Fits w (entry G (A a) (A b)).val)
    (i j : Fin keys.length) (xs ys : Tape) :
    ∃ t ≤ 12 * (keys.length * (keys.length * (4*w+8) + 2) + 1), ∃ tail : Tape,
      (compile machine).Halts t
        (setup (clean .outer (gramTape G A keys ++ xs) (unary i ++ (unary j ++ ys))))
        (setup (clean (.sub .fetch .done) (tail ++ xs)
          (ratField (∑ x : {x : Flow.Tree T // G.Accepted x},
            (A (keys.get i)).value x.val * (A (keys.get j)).value x.val) ++ ys))) := by
  obtain ⟨t, ht, tail, h⟩ := gram G A keys hf i j xs ys
  exact ⟨2*t, by omega, tail, simulate machine h⟩

/-- Bounds on the input automata and grammar suffice. No hypothesis on
the width of an already computed entry is needed. -/
theorem gram_data [Fintype {x : Flow.Tree T // G.Accepted x}] {D b N r : ℕ}
    (keys : List L) (hA : ∀ a, Data G (A a) D b) (C : Capacity G N)
    (hr : b ≤ 2^r) (i j : Fin keys.length) (xs ys : Tape) :
    ∃ t ≤ 12 * (keys.length * (keys.length * (4*(8*r*(N+1))+8) + 2) + 1), ∃ tail : Tape,
      (compile machine).Halts t
        (setup (clean .outer (gramTape G A keys ++ xs) (unary i ++ (unary j ++ ys))))
        (setup (clean (.sub .fetch .done) (tail ++ xs)
          (ratField (∑ x : {x : Flow.Tree T // G.Accepted x},
            (A (keys.get i)).value x.val * (A (keys.get j)).value x.val) ++ ys))) :=
  gram_tapes G A keys (fun a b => entry_fits (hA a) (hA b) C hr) i j xs ys

/-- With one input tape, the machine returns just the requested inner
product and erases the entire input, including unused rows. -/
theorem gram_query [Fintype {x : Flow.Tree T // G.Accepted x}] (keys : List L)
    (i j : Fin keys.length) :
    Query.Computes (Query.input i j (gramTape G A keys))
      (ratField (∑ x : {x : Flow.Tree T // G.Accepted x},
        (A (keys.get i)).value x.val * (A (keys.get j)).value x.val)) := by
  have h := matrix_query keys keys (fun a b => ((Flow.TreeGram.matrix G A).read (a,b)).val) i j
  rw [matrix_correct] at h
  exact h

end Gram
end IntervalSums.Machine.Lookup
