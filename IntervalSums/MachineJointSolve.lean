/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineJointTime
public import IntervalSums.MachineScalarSolve

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Joint signed optimization on four tapes

The input contains the original graph and both score families.
The machine computes the slots, counter graph, scalar transition
tables and priced grammar and runs the scalar dynamic program.
The answer is a list of original arc names or the failure bit.
-/

namespace IntervalSums.Machine.Joint
open Words Dyadic SumProgram Multitape
open scoped Classical
noncomputable section

set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {ι : Type} {n : ι → ℕ}
    {V G Y C I D A S J Z : ι → Type} [∀ i, Fintype (G i)] [∀ i, Fintype (C i)]
    [∀ i, Fintype (I i)] [∀ i, Fintype (D i)] [∀ i, DecidableEq (I i)]
    [∀ i, DecidableEq (C i)] [∀ i, Nonempty (C i)] [∀ i, Nonempty (I i)]
    [∀ i, Fintype (Z i)] [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)]
    (p : (i : ι) → Signed (V i) (G i) (Y i) (C i) (I i) (D i) (A i) (n i))
    (a : (i : ι) → Aux (V i) (G i) (S i) (J i) (Z i) (n i))

def evaluator := ScalePT.Evaluates (fun i => (a i).d.score) (fun i => (a i).code)

theorem solve (he : Signed.evaluator p) (hf : evaluator a) :
    ∃ out, PT (resource p a) (source p a) out ∧ ∀ i, (a i).goal (p i) (out i) := by
  have hr := prepare p a he
  have ht := ScalarRaw.result_pt (p := query p a) hf
  have h := hr.comp (ht.relax (hr.output.add (size p a)))
  exact project (fun i => (p i).canonical) a h (fun i => (query p a i).correct)

theorem tapes (he : Signed.evaluator p) (hf : evaluator a) :
    ∃ (q : Prog) (k : ℕ), ∀ i,
      let w := (a i).input (p i)
      let tm := compile q.machine
      let src := setup (q.start, streams w [])
      let d := Fintype.card (C i)
      let T := (w.length+1:ℝ)^k * ((p i).rawSize:ℝ) ^ ((6673*k:ℕ) * rate d (p i).ε) *
        (2:ℝ)^(((2^20*k:Nat):ℝ)/((a i).η:ℝ))
      ∃ out, (a i).goal (p i) out ∧ ∃ j : ℕ, (j:ℝ) ≤ T ∧
        ∃ v, tm.Halts j src (setup (v,streams out [])) ∧
          ∀ b ≤ j, ∀ c, tm.run b src = some c →
            (space c.2:ℝ) ≤ w.length + 4*T + 4 := by
  obtain ⟨_,h,ho⟩ := solve p a he hf
  exact resource_tapes p a h ho

end
end IntervalSums.Machine.Joint
