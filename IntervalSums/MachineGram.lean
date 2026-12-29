/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineCoefficients
public import IntervalSums.MachineFlatten
public import IntervalSums.MachineMatrix

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# From a materialized Gram matrix to the equations of the lift

The input uses the same matrix codec as the lookup machine. In the
general case it lists G j i in row i and column j. The automata Gram
matrix is symmetric, so the existing Gram tape can be used as is.
-/
namespace IntervalSums.Machine.Blocks
open Signed Signed.Gram SumProgram
open Lookup (cells rows)

set_option synthInstance.maxSize 65536

def program := SumProgram.seq Flatten.program Assemble.program

theorem shrink (rs : List (List Rat)) :
    (cells rs.flatten).length ≤ (rows rs).length := by
  induction rs with
  | nil => exact le_rfl
  | cons r rs ih =>
    rw [List.flatten_cons, show cells (r ++ rs.flatten) = cells r ++ cells rs.flatten from
      List.flatMap_append, show rows (r::rs) = (unary r.length ++ cells r) ++ rows rs from
      List.flatMap_cons, List.length_append, List.length_append, List.length_append]
    omega

variable {C D : Type} (keys : List (Signed.Fields C D))
variable (G : Signed.Fields C D → Signed.Fields C D → ℚ)

def source := matrixTape keys keys (fun i j => G j i)

theorem prepare :
    Runs Flatten.program (2*(source keys G).length) (source keys G) []
      (Assemble.source keys.length (input keys G)) [] ∧
    (Assemble.source keys.length (input keys G)).length ≤ (source keys G).length := by
  let rs := keys.map (fun i => keys.map (fun j => G j i))
  have hs : source keys G = unary keys.length ++ rows rs := by
    change unary rs.length ++ rows rs = _
    rw [show rs.length = keys.length by simp [rs]]
  have hf : input keys G = rs.flatten := List.flatMap_def
  rw [hs, hf, Assemble.source]
  exact ⟨Flatten.run _ _, by rw [List.length_append, List.length_append]
                             exact Nat.add_le_add_left (shrink rs) _⟩

variable [DecidableEq C] [DecidableEq D]

theorem materialize (hn : keys.Nodup) :
    let x := source keys G
    let y := encode keys (row G)
    Assemble.Computes program (20*x.length+2) x y ∧ y.length ≤ 3*x.length := by
  obtain ⟨a,b⟩ := prepare keys G
  have t := a.seq (Assemble.run _ _ (input_length keys G))
  rw [← generated keys G hn]
  constructor
  · rw [show 20*(source keys G).length+2 = 2*(10*(source keys G).length+1) by omega]
    exact Assemble.realize (t.mono (by omega))
  · exact (Assemble.length _ _ (input_length keys G)).trans (Nat.mul_le_mul_left 3 b)

section Grammar
open Flow Flow.TreeGram
variable {S T : Type} [Fintype S] [Fintype T] [DecidableEq S]
    [Fintype C] [Fintype D]
    (R : Flow.System S T) [DecidablePred R.root]
    {Q : Signed.Fields C D → Type} [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]
    (A : ∀ i, Automaton T (Q i)) [Fintype (Legal R)]

theorem gram_source : gramTape R A keys = source keys (treeMatrix R A) := by
  unfold gramTape source
  apply congrArg (matrixTape keys keys)
  funext i j
  rw [matrix_correct, treeMatrix_correct]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- All equations, including the padded rows, agree with the rational
output table, and the decoded feasible set projects to the prescribed set. -/
theorem gram (hn : keys.Nodup) (hc : ∀ i, i ∈ keys)
    (M : Legal R → C → ℝ) (Y : Legal R → D → ℝ)
    (h : ∀ (x : Legal R) i, ((A i).value x.val : ℝ) = pack 1 (M x) (Y x) i) :
    let x := gramTape R A keys
    let y := encode keys (row (treeMatrix R A))
    Assemble.Computes program (20*x.length+2) x y ∧ y.length ≤ 3*x.length ∧
    (∀ i j, coefficient keys y i j = ((outputTable R A).read (i,j)).val) ∧
    ∀ z : D → ℝ, projects M Y z ↔
      ∃ w : Aux C D → ℝ, (∀ c, 0 ≤ w c) ∧
        ∀ i, ∑ j, pack 1 w z j * (coefficient keys y i j : ℝ) = 0 := by
  rw [gram_source]
  obtain ⟨ht,hl⟩ := materialize keys (treeMatrix R A) hn
  refine ⟨ht, hl, ?_, ?_⟩
  · intro i j
    rw [decode keys _ hc, output_eq]
  · intro z
    simp only [decode keys _ hc, output_correct R A M Y h, output_eq]

end Grammar
end IntervalSums.Machine.Blocks
