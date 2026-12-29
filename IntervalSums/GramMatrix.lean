/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramTree
public import IntervalSums.TreeGramBits

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Materializing the rational coefficient table of the lift

Compute the Gram matrix once. Each output coefficient uses either a
constant or a signed lookup. The accounting includes a linear scan for
each lookup and the cost of writing the dense output table.
-/
namespace IntervalSums.Signed.Gram
open Finset Flow.TreeGram

set_option synthInstance.maxSize 2048

variable {C D : Type} [DecidableEq C] [DecidableEq D]

abbrev Output (C D : Type) := Fields (Aux C D) D

def lookup (G : Table (Fields C D × Fields C D)) (i : Fields C D) :
    Output C D → Work
  | none => ⟨if none = i then 1 else 0,1⟩
  | some (.inl (.inl c)) => ⟨if some (.inl c) = i then 1 else 0,1⟩
  | some (.inr d) => ⟨if some (.inr d) = i then 1 else 0,1⟩
  | some (.inl (.inr (.inl j))) =>
    let w := G.read (j,i)
    ⟨-w.val,w.ops+1⟩
  | some (.inl (.inr (.inr j))) => G.read (j,i)

def readRow (G : Table (Fields C D × Fields C D)) (ij : Output C D × Output C D) : Work :=
  match equation ij.1 with
  | none => ⟨0,1⟩
  | some i =>
    let w := lookup G i ij.2
    ⟨w.val,w.ops+1⟩

theorem readRow_eq (G : Table (Fields C D × Fields C D)) (i j : Output C D) :
    (readRow G (i,j)).val = row (fun u v => (G.read (u,v)).val) i j := by
  simp only [readRow,row]
  cases equation i
  · rfl
  rcases j with _|((_|_|_)|_) <;> rfl

theorem readRow_ops (G : Table (Fields C D × Fields C D)) (p : Output C D × Output C D) :
    (readRow G p).ops ≤ 2 * G.cells.card + 2 := by
  obtain ⟨i,j⟩ := p
  simp only [readRow]
  cases equation i
  · simp
  rcases j with _|((_|_|_)|_) <;> simp [lookup,Table.read]

variable [Fintype C] [Fintype D]

def materialize (G : Table (Fields C D × Fields C D)) : Table (Output C D × Output C D) :=
  Table.write G.ops (readRow G)

theorem materialize_eq (G : Table (Fields C D × Fields C D)) (i j : Output C D) :
    ((materialize G).read (i,j)).val = row (fun u v => (G.read (u,v)).val) i j := by
  rw [materialize,Table.read_write,readRow_eq]

theorem materialize_ops (G : Table (Fields C D × Fields C D)) :
    (materialize G).ops ≤ G.ops + (Fintype.card (Output C D))^2 * (2 * G.cells.card + 3) := by
  rw [materialize,Table.write_ops]
  apply Nat.add_le_add_left
  simpa only [Fintype.card_prod,pow_two,add_assoc] using Work.sum_ops_le (readRow_ops G)


omit [Fintype C] [Fintype D] in
theorem row_fits {bits : ℕ} (G : Fields C D → Fields C D → ℚ)
    (h : ∀ i j, Fits bits (G i j)) (i j : Output C D) :
    Fits bits (row G i j) := by
  have hp : 1 ≤ 2^bits := Nat.two_pow_pos bits
  have hz : Fits bits 0 := by simp [Fits,hp]
  have ho : Fits bits 1 := by simp [Fits,hp]
  have hn (i j) : Fits bits (-G i j) := by simpa [Fits] using h i j
  unfold row
  cases equation i
  · exact hz
  simp only [Option.elim_some]
  rcases j with _|((_|_|_)|_) <;> simp only [coefficients]
  all_goals first | exact h _ _ | exact hn _ _ | split <;> assumption

variable {S T : Type} [Fintype S] [Fintype T] [DecidableEq S]
    (G : Flow.System S T) [DecidablePred G.root]
    {Q : Fields C D → Type} [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]
    (A : ∀ i, Automaton T (Q i))

def outputTable := materialize (matrix G A)

theorem output_eq (i j : Output C D) :
    ((outputTable G A).read (i,j)).val = row (treeMatrix G A) i j := by
  rw [outputTable,materialize_eq]
  simp only [matrix_get]
  rfl

theorem output_ops {k : ℕ} (hk : ∀ i, Fintype.card (Q i) ≤ k) :
    (outputTable G A).ops ≤
      (Fintype.card (Fields C D))^2 *
        (cost (Fintype.card S) (Fintype.card S) (Fintype.card T) (k^2) + 1) +
      (Fintype.card (Output C D))^2 * (2 * (Fintype.card (Fields C D))^2 + 3) := by
  refine (materialize_ops (matrix G A)).trans (Nat.add_le_add (matrix_ops G A hk) ?_)
  have he : (matrix G A).cells.card = Fintype.card (Fields C D)^2 := by
    simp [matrix,Table.write,pow_two]
  rw [he]

theorem output_fits {d b N r : ℕ} (h : ∀ i, Data G (A i) d b) (c : Capacity G N)
    (hr : b ≤ 2^r) (i j : Output C D) :
    Fits (8 * r * (N+1)) ((outputTable G A).read (i,j)).val := by
  rw [output_eq]
  exact row_fits _ (fun x y => entry_fits (h x) (h y) c hr) _ _

theorem output_correct [Fintype (Legal G)] (M : Legal G → C → ℝ) (Y : Legal G → D → ℝ)
    (h : ∀ (x : Legal G) i, ((A i).value x.val : ℝ) = pack 1 (M x) (Y x) i) (y : D → ℝ) :
    projects M Y y ↔
      ∃ w : Aux C D → ℝ, (∀ c, 0 ≤ w c) ∧
        ∀ i, ∑ j, pack 1 w y j * (((outputTable G A).read (i,j)).val : ℝ) = 0 := by
  simp only [output_eq]
  exact formulation_rat M Y (fun x i => (A i).value x.val) h (treeMatrix G A)
    (treeMatrix_correct G A) y

end IntervalSums.Signed.Gram
