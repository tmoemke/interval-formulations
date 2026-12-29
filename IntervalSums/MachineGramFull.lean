/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineGramBudgetTapes
public import IntervalSums.MachineGramReaders

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Theorem 1 from the rational instance on four tapes

One control handles both choices of coordinates. It generates every grammar
and reader used to compute the matrix, including the test for the branch.
The objective is absent from the input. -/

namespace IntervalSums.Machine.GramLP
open Signed.Gram Multitape SumProgram

set_option synthInstance.maxSize 65536
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable {ι : Type} {n : ι → ℕ} {S A I Z : ι → Type}
    {p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)}
    [∀ i, Fintype (S i)] [∀ i, Fintype (A i)] [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    [∀ i, Fintype (Z i)] [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (A i)]
    [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (Z i)]
    [∀ i, DecidablePred (p i).P.initial] [∀ i, DecidablePred (p i).P.final]
    [∀ i j s a t, Decidable ((p i).P.transition j s a t)]

theorem rawTapes (he : Evaluates p) (hμ : ∀ i j, 0 < (p i).μ j)
    (hs : ∀ i, ∑ j, (p i).μ j = 1) (hn : ∀ i, 2 ≤ n i) :
    ∃ (q : Prog) (k v : ℕ), ∀ i,
      let a := p i
      let M := a.matrix (fun j => (hμ i j).le)
      let tm := compile q.machine
      let src := setup (q.start, streams a.input [])
      let T := Candidates.cappedBound a.power.real (n i) a.L (1/(a.ε:ℝ)) k
      (∀ r, M.Correct a.P a.μ a.power.real a.ε a.countBound (a.workBound v r) r a.L) ∧
        ∃ out, Carries a.aa a.zs M out ∧ ∃ j : ℕ, (j:ℝ) ≤ T ∧
          ∃ w, tm.Halts j src (setup (w,streams out [])) ∧
            ∀ b ≤ j, ∀ c, tm.run b src = some c →
              (space c.2:ℝ) ≤ a.input.length + 4*T + 4 := by
  exact matrixTapes he hμ hs hn
    (readers he (fun i j => (hμ i j).le) hn (bRequest p) (bCompact p))

end IntervalSums.Machine.GramLP
