/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineCodec
public import IntervalSums.EnumerateBits
public import IntervalSums.TreeGramBounds

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Relating the two arithmetic budgets to physical binary fields

The dynamic program reserves one extra bit compared with the Gram recurrence.
Both conventions give linear length bounds for the same representation. For
a dense matrix, both axis orders are explicit and the decoded coefficient
at every in-range pair of indices is the specified rational.
-/
namespace IntervalSums.Machine

theorem bits_length {x : ℚ} {b : ℕ} (h : Enumerate.Bits b x) :
    (ratField x).length ≤ 4 * b + 3 :=
  length_ratField_le h.lt.1 h.lt.2

theorem bits_of_length (x : ℚ) : Enumerate.Bits (ratField x).length x := by
  have hn : x.num.natAbs < 2 ^ digits x.num.natAbs := Nat.lt_log2_self
  have hd : x.den < 2 ^ digits x.den := Nat.lt_log2_self
  have h := Enumerate.Bits.of_lt (b := digits x.num.natAbs + digits x.den) (x := x)
    (hn.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)))
    (hd.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)))
  exact h.mono (by rw [length_ratField]; omega)

theorem bits_of_fits {x : ℚ} {w : ℕ} (h : Flow.TreeGram.Fits w x) :
    Enumerate.Bits (w+1) x := by
  constructor
  · rw [pow_succ']
    exact Nat.mul_le_mul_left _ h.1
  · rw [pow_succ']
    exact Nat.mul_le_mul_left _ h.2

theorem fits_length {x : ℚ} {w : ℕ} (h : Flow.TreeGram.Fits w x) :
    (ratField x).length ≤ 4 * w + 7 := by
  exact (bits_length (bits_of_fits h)).trans (by omega)

variable {ι κ : Type}

def matrixTape (rows : List ι) (cols : List κ) (M : ι → κ → ℚ) : Tape :=
  Codec.rat.list.list.encode (rows.map fun i => cols.map (M i))

def readEntry? (xs : Tape) (i j : ℕ) : Option ℚ := do
  let m ← Codec.rat.list.list.decode? xs
  let row ← m[i]?
  row[j]?

theorem read_matrixTape (rows : List ι) (cols : List κ) (M : ι → κ → ℚ)
    (i : Fin rows.length) (j : Fin cols.length) :
    readEntry? (matrixTape rows cols M) i j = some (M (rows.get i) (cols.get j)) := by
  simp [readEntry?, matrixTape, List.get_eq_getElem]

theorem length_matrixTape {M : ι → κ → ℚ} {w : ℕ} (rows : List ι) (cols : List κ)
    (h : ∀ i j, Flow.TreeGram.Fits w (M i j)) :
    (matrixTape rows cols M).length ≤ rows.length * (cols.length * (4*w+8) + 2) + 1 := by
  have hr (row : List ℚ) (hr : row ∈ rows.map fun i => cols.map (M i)) :
      (Codec.rat.list.encode row).length ≤ cols.length * (4*w+8) + 1 := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
    have hc (x : ℚ) (hx : x ∈ cols.map (M i)) :
        (Codec.rat.encode x).length ≤ 4*w + 7 := by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
      exact fits_length (h i j)
    simpa only [List.length_map] using Codec.rat.length_list_le _ hc
  simpa only [matrixTape, List.length_map] using Codec.rat.list.length_list_le _ hr

section Gram
open Flow Flow.TreeGram

variable {S T L : Type} [Fintype S] [Fintype T] [DecidableEq S]
    (G : System S T) [DecidablePred G.root]
    {Q : L → Type} [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]
    (A : ∀ i, Automaton T (Q i)) [Fintype L] [DecidableEq L]

/-- Supply the order of the coordinate labels explicitly. All coefficients
are obtained from the finite table, without enumerating the accepted trees. -/
def gramTape (keys : List L) : Tape :=
  matrixTape keys keys (fun i j => ((matrix G A).read (i,j)).val)

theorem read_gramTape [Fintype {x : Flow.Tree T // G.Accepted x}] (keys : List L)
    (i j : Fin keys.length) :
    readEntry? (gramTape G A keys) i j =
      some (∑ x : {x : Flow.Tree T // G.Accepted x},
        (A (keys.get i)).value x.val * (A (keys.get j)).value x.val) := by
  rw [gramTape, read_matrixTape, matrix_correct]

theorem length_gramTape {w : ℕ} (keys : List L)
    (h : ∀ i j, Fits w (entry G (A i) (A j)).val) :
    (gramTape G A keys).length ≤ keys.length * (keys.length * (4*w+8) + 2) + 1 := by
  apply length_matrixTape
  intro i j
  rw [matrix_get]
  exact h i j

end Gram
end IntervalSums.Machine
