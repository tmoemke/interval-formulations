/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineGramPairs
public import IntervalSums.MachineDot

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Tape time for the reductions in a Gram entry

Once the indicated pairs have been placed on the input tape, one finite
control computes either a new table cell or the final Gram entry. Each
binary product and every partial sum is reduced before the next operation.
The bounds depend on the numbers of tuple and state indices, the subtree
capacity and the input bit widths. No width bound on partial sums is needed.

This covers the dot products. Constructing the operand streams, including
the first child product for split terms, is outside these time bounds.
-/
namespace IntervalSums.Machine.GramDot
open Flow Flow.TreeGram Multitape
open Enumerate (Input)

private theorem time_mono {l k : ℕ} (h : l ≤ k) : Dot.time l ≤ Dot.time k := by
  have hm := Canonical.stackTime_mono .mul h
  have ha := Canonical.stackTime_mono .add (show 4*l+6 ≤ 4*k+6 by omega)
  have hc : Dot.cost l ≤ Dot.cost k := by unfold Dot.cost; omega
  have hp := Nat.mul_le_mul h (Nat.add_le_add_right hc 2)
  unfold Dot.time Dot.Loop.stackTime
  omega

/-- The same bounds apply under every enumeration of the index sets. -/
theorem length_order {α : Type} [Fintype α] (order : Input α) :
    order.data.length = Fintype.card α := by
  classical
  have h : order.data.toFinset = Finset.univ := by
    ext x
    simp [order.complete]
  rw [← List.toFinset_card_of_nodup order.nodup,h,Finset.card_univ]

def Computes (pairs : List Dot.Pair) (result : ℚ) (l : ℕ) : Prop :=
  let tm := compile Dot.machine
  let src := setup (Dot.initial (Dot.input pairs) [])
  (Dot.input pairs).length ≤ l ∧
  ∃ n ≤ Dot.time l, tm.Halts n src (setup (Dot.final [] (ratField result))) ∧
    ∀ k ≤ n, ∀ z, tm.run k src = some z → space z.2 ≤ l + 4*Dot.time l + 4

theorem computes {pairs : List Dot.Pair} {r : ℚ} {l : ℕ}
    (hv : Dot.dot pairs = r) (hl : (Dot.input pairs).length ≤ l) : Computes pairs r l := by
  subst r
  obtain ⟨n,hn,h,hs⟩ := Dot.computes pairs
  have ht := time_mono hl
  refine ⟨hl,n,hn.trans ht,h,?_⟩
  intro k hk z hz
  have := hs k hk z hz
  omega

variable {S T Q R : Type} [Fintype S] [Fintype T] [Fintype Q] [Fintype R]
    [DecidableEq S] [DecidableEq Q] [DecidableEq R]
    (G : System S T) [DecidablePred G.root]
    (A : Automaton T Q) (B : Automaton T R) {D b N r : ℕ}

/-- A cell reduction at any depth. The bound is uniform over the chosen
state and depth. Its payload has at most one row per grammar tuple, and a
split row contains one pair per pair of child states. -/
theorem cell_tapes (hA : Data G A D b) (hB : Data G B D b) (C : Capacity G N)
    (hr : b ≤ 2^r) (ts : Input T) (qs : Input (Q × R)) (d : ℕ) (s : S) (q : Q × R) :
    Computes (cellPairs G (A.tensor B) ts qs d s q)
      ((table G (A.tensor B) (d+1)).read (s,q)).val
      (bound (8*r*(N+1)) (Fintype.card T * pairBound (Fintype.card Q * Fintype.card R))) := by
  apply computes (cell_dot ..)
  have h := cell_input G A B hA hB C hr ts qs d s q
  rwa [length_order, length_order, Fintype.card_prod] at h

/-- Final dot product on the table after `card S` rounds. The conclusion
identifies the output with the inner product over accepted trees. That
index set occurs only on the specification side. -/
theorem entry_tapes [Fintype {x : Flow.Tree T // G.Accepted x}]
    (hA : Data G A D b) (hB : Data G B D b) (C : Capacity G N)
    (hr : b ≤ 2^r) (ss : Input S) (qs : Input (Q × R)) :
    Computes (entryPairs G A B ss qs)
      (∑ x : {x : Flow.Tree T // G.Accepted x}, A.value x.val * B.value x.val)
      (bound (8*r*(N+1)) (Fintype.card S * (Fintype.card Q * Fintype.card R))) := by
  apply computes (entry_dot ..)
  have h := entry_input G A B hA hB C hr ss qs
  rwa [length_order, length_order, Fintype.card_prod] at h

end IntervalSums.Machine.GramDot
