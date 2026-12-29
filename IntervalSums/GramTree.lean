/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramJoint
public import IntervalSums.TreeGramCorrect

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Compiling the rows of a tree-based lift

The index type of accepted trees occurs only in the correctness
statement. Generating a row uses two coordinate automata at a time.
-/
namespace IntervalSums.Signed.Gram
open Finset Mixed Flow Flow.TreeGram

variable {U T L : Type} [Fintype U] [Fintype T] [DecidableEq U]
    (G : Flow.System U T) [DecidablePred G.root]
    {Q : L → Type} [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]
    (B : ∀ i, Automaton T (Q i))

def treeMatrix (i j : L) : ℚ := (entry G (B i) (B j)).val

abbrev Legal := {x : Flow.Tree T // G.Accepted x}

section Correct
variable [Fintype (Legal G)]

theorem treeMatrix_correct (i j : L) :
    treeMatrix G B i j =
      ∑ x : Legal G, (B i).value x.val * (B j).value x.val :=
  entry_correct G (B i) (B j)

end Correct

section Formulation

variable {n : ℕ} {S A I Z C : Type} [Fintype A] [Fintype Z] [Fintype C]
    [DecidableEq A] [DecidableEq Z] [DecidableEq C]
    {R : Fields C (axes n A Z) → Type}
    [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]
    (D : ∀ i, Automaton T (R i))

def treeRows := row (treeMatrix G D)

variable [Fintype (Legal G)] (M : Legal G → C → ℝ) (Y : Legal G → axes n A Z → ℝ)
    (hd : ∀ (x : Legal G) i, ((D i).value x.val : ℝ) = pack 1 (M x) (Y x) i)

include hd in
theorem tree_linear (e : Fin n × A → ℝ) (v : Z → ℝ) :
    (e,v) ∈ region M Y ↔
      ∃ w : Aux C (axes n A Z) → ℝ, (∀ c, 0 ≤ w c) ∧
        ∀ i, ∑ j, pack 1 w (Sum.elim e v) j * (treeRows G D i j : ℝ) = 0 :=
  linear M Y (fun x i => (D i).value x.val) hd (treeMatrix G D) (treeMatrix_correct G D) e v

variable [Fintype I] [Nonempty I] (P : Instance n A S I Z)
    {μ : I → ℝ} {p : Exponent} {ε budget : ℝ}

include hd in
theorem tree_jointLP
    (ha : Approx (fun z => (P.addr z).index) μ p ε (jointHull P) (region M Y))
    (hb : ((Fintype.card C + 2 * (Fintype.card C +
        (n * Fintype.card A + Fintype.card Z) + 1) : ℕ) : ℝ) ≤ budget) :
    JointLP P μ p ε budget :=
  jointLP M Y (fun x i => (D i).value x.val) hd (treeMatrix G D)
    (treeMatrix_correct G D) P ha hb

end Formulation

end IntervalSums.Signed.Gram
