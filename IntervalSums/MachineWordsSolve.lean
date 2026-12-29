/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineWordsGraph
public import IntervalSums.MachinePathResult
public import IntervalSums.MachineDyadicBudget

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Signed optimization on four tapes

The input gives only the original graph, query and price data and the
slot map. The control builds the expanded graph and returns a sequence
of names from the original graph. On infeasibility it writes just a zero.
Both cases have the same time and space guarantees.
-/
namespace IntervalSums.Machine.Words.Signed
open CutSize Dyadic Path Path.Counter SumProgram Multitape

variable {ι : Type} {R n : ι → ℕ} {x : ι → Tape}
    {V G Y C I D A : ι → Type} [∀ i, Fintype (C i)] [∀ i, Fintype (I i)]
    [∀ i, Fintype (D i)] [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (C i)]
    [∀ i, Nonempty (C i)] [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (G i)]
    [∀ i, Nonempty (I i)]
    (p : (i : ι) → Signed (V i) (G i) (Y i) (C i) (I i) (D i) (A i) (n i))

theorem solve_pt (he : evaluator p) (h : PT R x (fun i => (p i).input))
    (ht : Bound R (states p)) :
    ∃ out, PT R x out ∧ ∀ i, (p i).guarantee (out i) := by
  have hg := graph_pt p he h ht
  obtain ⟨mid,hm,ho⟩ := indices p hg
  choose q hq using ho
  have hout := option_pt (fun i => (p i).layout) hg q (hm.eq (by
    intro i
    have hh := hq i
    cases e : q i with
    | none => rw [e] at hh; exact hh.1
    | some t => rw [e] at hh; exact hh.1))
  refine ⟨_,hout,fun i => ?_⟩
  have hh := hq i
  cases e : q i with
  | none =>
    rw [e] at hh
    exact Or.inl ⟨rfl,hh.2⟩
  | some t =>
    rw [e] at hh
    obtain ⟨z,hz,hbest⟩ := hh.2
    exact Or.inr ⟨z,by rw [← hz]; rfl,hbest⟩

def budget (i : ι) :=
  solverBudget (p i).input (p i).u (Fintype.card (I i)) (Fintype.card (C i)) (p i).ε

theorem solve (he : evaluator p) :
    ∃ out, PT (budget p) (fun i => (p i).input) out ∧ ∀ i, (p i).guarantee (out i) := by
  let tape := fun i => (p i).input
  let u := fun i => (p i).u
  let m := fun i => Fintype.card (I i)
  let d := fun i => Fintype.card (C i)
  let ε := fun i => (p i).ε
  exact solve_pt p he (PT.id (budgetShort tape u m d ε)) (budgetCount tape u m d ε)

/-- End-to-end uniform complexity. In the separated bound the degree
on the bit length does not depend on dimension or accuracy. The
machine returns a path in the original alphabet, or proves emptiness. -/
theorem tapes (he : evaluator p) :
    ∃ (q : Prog) (k : ℕ), ∀ i,
      let w := (p i).input
      let tm := compile q.machine
      let src := setup (q.start, streams w [])
      let m := Fintype.card (I i)
      let d := Fintype.card (C i)
      let T := (w.length+1:ℝ)^k *
        (structuralSize (p i).u m d:ℝ) ^ ((6673*k:ℕ) * rate d (p i).ε)
      ∃ out, (p i).guarantee out ∧ ∃ j : ℕ, (j:ℝ) ≤ T ∧
        ∃ v, tm.Halts j src (setup (v,streams out [])) ∧
          ∀ a ≤ j, ∀ b, tm.run a src = some b →
            (space b.2:ℝ) ≤ w.length + 4*T + 4 := by
  obtain ⟨out,h,ho⟩ := solve p he
  unfold budget at h
  obtain ⟨q,k,hq⟩ := separatedTapes (fun i => Fintype.card_pos (α := C i))
    (fun i => (p i).positive) (fun i => (p i).atMostOne) h
  exact ⟨q,k,fun i => ⟨out i,ho i,hq i⟩⟩

end IntervalSums.Machine.Words.Signed
