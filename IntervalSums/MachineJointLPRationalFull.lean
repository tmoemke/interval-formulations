/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineGramReaders
public import IntervalSums.MachineJointLPRational

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The common tape bound for rational p and q, with zero denoting infinity -/

namespace IntervalSums.Machine.JointLP
open Words Mixed CutPaths CutCompose Multitape SumProgram
open scoped Classical
noncomputable section

set_option maxHeartbeats 850000
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

variable {ι : Type} {n : ι → ℕ}
    {V G Y C I D A S J Z : ι → Type} [∀ i, Fintype (G i)] [∀ i, Fintype (C i)]
    [∀ i, Fintype (I i)] [∀ i, Nonempty (C i)] [∀ i, DecidableEq (C i)]
    [∀ i, Fintype (V i)] [∀ i, Fintype (D i)] [∀ i, Fintype (Y i)] [∀ i, Nonempty (I i)]
    [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)] [∀ i, Fintype (Z i)]
    (p : (i : ι) → Signed (V i) (G i) (Y i) (C i) (I i) (D i) (A i) (n i))
    (a : (i : ι) → Extra (V i) (G i) (S i) (J i) (Z i) (n i))
    (μ : (i : ι) → I i → ℚ) (r : ι → Signed.Gram.Parameters.Power)
    (hν : ∀ i j, 0 < (a i).ν j)

theorem rationalTapes (he : Signed.evaluator p) (hf : evaluator a)
    (hμ : ∀ i j, 0 < μ i j) (hs : ∀ i, ∑ j, μ i j = 1)
    (ht : ∀ i, ∑ j, (a i).ν j = 1) (hn : ∀ i, 1 ≤ n i) :
    ∃ (q : Prog) (k v : ℕ), ∀ i,
      let w := rationalSource p a μ r i
      let tm := compile q.machine
      let src := setup (q.start, streams w [])
      let T := rationalTime p a μ r i k
      ∃ out, Output p a μ (fun i => (r i).real) hν v i out ∧ ∃ j : ℕ, (j:ℝ) ≤ T ∧
        ∃ g, tm.Halts j src (setup (g,streams out [])) ∧
          ∀ b ≤ j, ∀ c, tm.run b src = some c →
            (space c.2:ℝ) ≤ w.length + 4*T + 4 := by
  apply rationalTapesOfReaders p a μ r hν he hf hμ hs ht hn
  intro T ω δ
  let b := query p a (fun i => (r i).real) T ω δ
  exact GramLP.readers (p := b) hf (fun i j => (hν i j).le)
    (fun i => Nat.succ_le_succ (hn i)) (GramLP.bRequest b) (GramLP.bCompact b)

end
end IntervalSums.Machine.JointLP
