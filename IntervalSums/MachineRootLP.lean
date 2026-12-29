/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineRootSums
public import IntervalSums.MachineDotGram
public import IntervalSums.MachineGram

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# All final Gram sums and the LP in one run

List the root weights and final table values for each pair of coordinate
automata. The machine starts from these operands. No Gram entry is supplied
and no list of accepted trees occurs in the input.
-/
namespace IntervalSums.Machine.GramDot
open Signed Signed.Gram Flow Flow.TreeGram
open Enumerate (Input)

set_option synthInstance.maxSize 65536

variable {C D S T : Type} [Fintype S] [Fintype T] [DecidableEq S]
    (G : System S T) [DecidablePred G.root]
    {Q : Signed.Fields C D → Type} [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]
    (A : ∀ i, Automaton T (Q i))
    (ss : Input S) (order : ∀ i j, Input (Q i × Q j)) (keys : List (Signed.Fields C D))

def operands := keys.flatMap fun i => keys.map fun j =>
  entryPairs G (A j) (A i) ss (order j i)

def source := RootSums.input keys.length (operands G A ss order keys)

theorem count_operands : (operands G A ss order keys).length = keys.length^2 := by
  simp [operands, List.length_flatMap, Nat.pow_two]

private theorem batch_bound (xs : RootSums.ArrayOfPairs) {k : ℕ}
    (h : ∀ p ∈ xs, (Dot.input p).length ≤ k) :
    (Batch.input xs).length ≤ xs.length*k := by
  induction xs with
  | nil => simp [Batch.input]
  | cons p xs ih =>
    rw [show Batch.input (p::xs) = Dot.input p ++ Batch.input xs from List.flatMap_cons,
      List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm _ k]
    exact Nat.add_le_add (h _ List.mem_cons_self)
      (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem source_length {d b N r k : ℕ} (h : ∀ i, Data G (A i) d b)
    (c : Capacity G N) (hr : b ≤ 2^r) (hq : ∀ i, Fintype.card (Q i) ≤ k) :
    (source G A ss order keys).length ≤
      keys.length+1 + keys.length^2 * bound (8*r*(N+1)) (Fintype.card S * k^2) := by
  rw [source, RootSums.input, List.length_append, length_unary, ← count_operands G A ss order keys]
  apply Nat.add_le_add_left
  apply batch_bound
  intro ps hp
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hp
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
  have he := entry_input G (A j) (A i) (h j) (h i) c hr ss (order j i)
  rw [length_order, length_order, Fintype.card_prod] at he
  exact he.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (by rw [pow_two]; exact Nat.mul_le_mul (hq j) (hq i)))) _)

theorem values :
    RootSums.values (operands G A ss order keys) = Blocks.input keys (treeMatrix G A) := by
  simp only [RootSums.values, operands, List.map_flatMap, List.map_map, Function.comp_def,
    entryPairs, roots_dot, Blocks.input]
  rfl

variable [DecidableEq C] [DecidableEq D] [Fintype C] [Fintype D]

/-- The executable evaluator and the semantic tape computation agree on
the LP. The decoder recovers even the padded rows of the existing table. -/
theorem print (hn : keys.Nodup) (hc : ∀ i, i ∈ keys) :
    let x := source G A ss order keys
    let y := Blocks.encode keys (row (treeMatrix G A))
    Assemble.Computes RootSums.program (RootSums.time x.length) x y ∧
    RootSums.execute x = some y ∧
    ∀ i j, Blocks.coefficient keys y i j = ((outputTable G A).read (i,j)).val := by
  have he := count_operands G A ss order keys
  have ht := RootSums.computes _ _ he
  have hv := RootSums.execute_eq _ _ he
  rw [RootSums.output, values, Blocks.generated keys _ hn] at ht hv
  refine ⟨ht,hv,?_⟩
  intro i j
  rw [Blocks.decode keys _ hc, output_eq]

end IntervalSums.Machine.GramDot
