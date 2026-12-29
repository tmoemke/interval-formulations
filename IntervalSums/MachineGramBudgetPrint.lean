/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineGramBudgetRoom

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The scalar LP at the structural and physical input sizes

Structural size is the maximum of the word length and four input
cardinalities. The time bound uses the actual number of input bits.
The polynomial output bound for score calls follows from their uniform
tape evaluator, including calls at all rational points on the boundary.
-/

namespace IntervalSums.Machine.GramLP
open Signed.Gram TurnRead.Physical.Build.Closed

set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
noncomputable section

namespace Request
variable {n : ℕ} {S A I Z : Type} (p : Request S A I Z n)
    [Fintype I] [Fintype A] [Fintype S] [Fintype Z]

def N (_ : Request S A I Z n) := max n (max (Fintype.card I) (max (Fintype.card S)
  (max (Fintype.card A) (Fintype.card Z))))

theorem N_le : p.N ≤ p.L :=
  max_le p.size_n (max_le p.size_I (max_le p.size_S (max_le p.size_A p.size_Z)))

variable [Nonempty I] [DecidableEq S] [DecidableEq A] [DecidableEq Z] [DecidableEq I]
    [DecidablePred p.P.initial] [DecidablePred p.P.final]
    [∀ j s a t, Decidable (p.P.transition j s a t)]

def matrix (hμ : ∀ i, 0 ≤ p.μ i) :=
  printLP p.d p.ε p.qs p.hn p.he p.h1 hμ p.ss p.aa p.power

def countBound :=
  Candidates.cappedBound p.power.real n p.N (1/(p.ε:ℝ)) (Time.D' Candidates.degree 56)

def workBound (v r : ℕ) :=
  Candidates.cappedBound p.power.real n p.L (1/(p.ε:ℝ))
    (Grammar.workDegree Candidates.degree readerPower v r)

theorem verified (hμ : ∀ i, 0 < p.μ i) (hs : ∑ i, p.μ i = 1) (hn : 2 ≤ n) (v r : ℕ)
    (ho : p.d.toData.Oracle p.L (p.L^v) (Fintype.card I)) :
    let M := p.matrix (fun i => (hμ i).le)
    M.Correct p.P p.μ p.power.real p.ε p.countBound (p.workBound v r) r p.L ∧
    M.Readable (p.workBound v r) r p.L ∧
    TimeBound p.d p.ε p.qs p.hn p.he p.h1 (fun i => (hμ i).le) p.ss p.aa p.power
      p.N p.L p.L (p.L^v) v r :=
  printLP_capped p.d p.ε p.qs p.hn p.he p.h1 (fun i => (hμ i).le) p.ss p.aa p.power v r hn
    (by unfold N; omega) (by unfold N; omega) (by unfold N; omega)
    (by unfold N; omega) (by unfold N; omega) p.N_le p.size_data ho le_rfl le_rfl
    p.size_mass p.size_power hμ hs

end Request

variable {ι : Type} {n : ι → ℕ} {S A I Z : ι → Type}
    {p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i)}
    [∀ i, Fintype (S i)] [∀ i, Fintype (A i)] [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    [∀ i, Fintype (Z i)] [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (A i)]
    [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (Z i)]
    [∀ i, DecidablePred (p i).P.initial] [∀ i, DecidablePred (p i).P.final]
    [∀ i j s a t, Decidable ((p i).P.transition j s a t)]

theorem verified (he : Evaluates p) (hμ : ∀ i j, 0 < (p i).μ j)
    (hs : ∀ i, ∑ j, (p i).μ j = 1) (hn : ∀ i, 2 ≤ n i) :
    ∃ v : ℕ, ∀ (r : ℕ) (i : ι),
      let q := p i
      let M := q.matrix (fun j => (hμ i j).le)
      M.Correct q.P q.μ q.power.real q.ε q.countBound (q.workBound v r) r q.L ∧
      M.Readable (q.workBound v r) r q.L ∧
      TimeBound q.d q.ε q.qs q.hn q.he q.h1 (fun j => (hμ i j).le) q.ss q.aa q.power
        q.N q.L q.L (q.L^v) v r := by
  obtain ⟨v,hv⟩ := oracle he
  exact ⟨v,fun r i => (p i).verified (hμ i) (hs i) (hn i) v r (hv i)⟩

end
end IntervalSums.Machine.GramLP
