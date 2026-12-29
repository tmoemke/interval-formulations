/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineScalarRules
public import IntervalSums.EnumerateCached

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Scalar optimization from rational data on a four-tape machine

The sole external subroutine is a uniform polynomial-time evaluator
of the supplied score descriptions on the rational unit square.
The running time charges for the evaluator, the production list,
the dynamic program and writing the solution.
-/
namespace IntervalSums.Machine.ScalarRaw
open SumProgram Multitape
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
namespace Request
variable {S A I Z : Type} {n : ℕ} (p : Request S A I Z n)
    [Fintype I] [Nonempty I] [Fintype Z]

def guarantee (out : Tape) :=
  let c := fun j e => (p.c j e:ℝ)
  let v := fun z => (p.w z:ℝ)
  (out = [false] ∧ ∀ x, ¬ p.P.Accepted x) ∨
    ∃ x, out = true :: table p.ak (List.ofFn x) ∧ p.P.Accepted x ∧
      ∀ y, p.P.Accepted y → p.P.payoff c v y - p.ε * mass v ≤ p.P.payoff c v x

noncomputable def answer := (p.d.solve p.ε p.qs p.hn p.he p.h1 p.ss p.aa p.w p.c).1

theorem encoded : p.scalar.result = Catalog.opt (table p.ak) p.answer := by
  change p.scalar.print p.answer = _
  cases p.answer <;> rfl

theorem cached :
    p.scalar.result = Catalog.opt (table p.ak)
      (p.d.cached p.ε p.qs p.hn p.he p.h1 p.ss p.aa p.w p.c).1 := by
  rw [p.d.cached_eq,p.d.measured_eq]
  exact p.encoded

theorem correct : p.guarantee p.scalar.result := by
  rw [encoded]
  have hh := (p.d.correct p.ε p.qs p.hn p.he p.h1 p.ss p.aa p.w p.c).1
  unfold answer
  cases h : (p.d.solve p.ε p.qs p.hn p.he p.h1 p.ss p.aa p.w p.c).1 with
  | none =>
    rw [h] at hh
    exact Or.inl ⟨rfl, not_exists.mp hh⟩
  | some l =>
    rw [h] at hh
    obtain ⟨x,hx,hacc,hbest⟩ := hh
    exact Or.inr ⟨x,by rw [hx]; rfl,hacc,hbest⟩

end Request

variable {ι : Type} {n : ι → ℕ}
    {S A I Z : ι → Type} (p : (i : ι) → Request (S i) (A i) (I i) (Z i) (n i))
    [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)] [∀ i, Fintype (Z i)]

/-- Theorem 4, with one control for the entire input family. -/
theorem solveTapes (he : Evaluates p) :
    ∃ (q : Prog) (k : ℕ), ∀ i,
      let w := (p i).input
      let tm := compile q.machine
      let src := setup (q.start, streams w [])
      let T := (w.length+2:ℝ)^k * (2:ℝ)^(((2^20*k:ℕ):ℝ)/((p i).ε:ℝ))
      ∃ out, (p i).guarantee out ∧ ∃ j : ℕ, (j:ℝ) ≤ T ∧
        ∃ v, tm.Halts j src (setup (v,streams out [])) ∧
          ∀ a ≤ j, ∀ b, tm.run a src = some b →
            (space b.2:ℝ) ≤ w.length + 4*T + 4 := by
  obtain ⟨q,k,h⟩ := tapes (fun i => (p i).he) (fun i => (p i).h1) (result_pt he)
  exact ⟨q,k,fun i => ⟨(p i).scalar.result,(p i).correct,h i⟩⟩

end IntervalSums.Machine.ScalarRaw
