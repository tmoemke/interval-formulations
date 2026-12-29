/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineGramBudgetJoin

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Scalar LP tape theorem for a supplied implementation of the two test families

The controls supplying these families take only the request tape as
input. The conclusion combines the time, the complete numerical
matrix, its structural size, and the two approximation directions.
-/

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

theorem matrixTapes (he : Evaluates p) (hμ : ∀ i j, 0 < (p i).μ j)
    (hs : ∀ i, ∑ j, (p i).μ j = 1) (hn : ∀ i, 2 ≤ n i)
    (hr : Readers (resource p) (fun i => (p i).input) p (fun i j => (hμ i j).le)) :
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
  obtain ⟨v,hv⟩ := verified he hμ hs hn
  obtain ⟨out,h,ho⟩ := matrix_pt (bRequest p) (bCompact p) hr
  obtain ⟨q,k,hq⟩ := tapes (p := fun i => (p i).power)
    (fun i => (p i).size_n) (fun i => (p i).he) (fun i => (p i).h1) h
  exact ⟨q,k,v,fun i => ⟨fun r => (hv r i).1,out i,ho i,hq i⟩⟩

end IntervalSums.Machine.GramLP
