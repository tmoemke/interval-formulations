/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineDyadicPack
public import IntervalSums.MachineWordsSolve

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Signed optimization from the original increments

For a uniform exact evaluator of the score descriptions, one finite
control optimizes every signed objective in the input family. It
constructs the slot map, all counter lists, the expanded graph and its
prices on tape. It writes either a path in the original arc alphabet
or the infeasibility flag. The bit-length factor has a fixed exponent.
-/

namespace IntervalSums.Machine.Words.Signed
open Dyadic SumProgram Multitape

section Size
variable {V G Y C I D A : Type} {n : ℕ} [Fintype G] [Fintype C] [Fintype I]
    (p : Signed V G Y C I D A n)

/-- Structural charge for positions, queries, dimension and the
largest allowed contribution at each step. -/
noncomputable def rawSize :=
  n + Fintype.card I + Fintype.card C + 2 + ∑ j, CutSize.largest p.X p.P j

theorem structural_le :
    structuralSize p.canonical.u (Fintype.card I) (Fintype.card C) ≤ p.rawSize := by
  have := p.canonical_bound
  unfold rawSize structuralSize
  omega

theorem rawSize_le [Fintype V] [Fintype D] :
    p.rawSize ≤ CutSize.inputSize p.X p.P + 2 := by
  unfold rawSize CutSize.inputSize
  omega

end Size

variable {ι : Type} {n : ι → ℕ}
    {V G Y C I D A : ι → Type} [∀ i, Fintype (G i)] [∀ i, Fintype (C i)]
    [∀ i, Fintype (I i)] [∀ i, Fintype (D i)] [∀ i, DecidableEq (I i)]
    [∀ i, DecidableEq (C i)] [∀ i, Nonempty (C i)] [∀ i, Nonempty (I i)]
    [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (G i)]
    (p : (i : ι) → Signed (V i) (G i) (Y i) (C i) (I i) (D i) (A i) (n i))

noncomputable def rawBudget (i : ι) :=
  solverBudget (p i).rawInput (p i).canonical.u (Fintype.card (I i))
    (Fintype.card (C i)) (p i).ε

theorem rawSolve (he : evaluator p) :
    ∃ out, PT (rawBudget p) (fun i => (p i).rawInput) out ∧ ∀ i, (p i).guarantee (out i) := by
  let tape := fun i => (p i).rawInput
  let u := fun i => (p i).canonical.u
  let m := fun i => Fintype.card (I i)
  let d := fun i => Fintype.card (C i)
  let ε := fun i => (p i).ε
  have h := canonicalPT p (PT.id (budgetShort tape u m d ε))
  exact solve_pt (fun i => (p i).canonical) he h (budgetCount tape u m d ε)


/-- Separated time estimate with a fixed polynomial in the actual tape length.
No slot map or counter tables occur on the input tape. -/
theorem rawTapes (he : evaluator p) :
    ∃ (q : Prog) (k : ℕ), ∀ i,
      let w := (p i).rawInput
      let tm := compile q.machine
      let src := setup (q.start, streams w [])
      let d := Fintype.card (C i)
      let T := (w.length+1:ℝ)^k * ((p i).rawSize:ℝ) ^ ((6673*k:ℕ) * rate d (p i).ε)
      ∃ out, (p i).guarantee out ∧ ∃ j : ℕ, (j:ℝ) ≤ T ∧
        ∃ v, tm.Halts j src (setup (v,streams out [])) ∧
          ∀ a ≤ j, ∀ b, tm.run a src = some b →
            (space b.2:ℝ) ≤ w.length + 4*T + 4 := by
  obtain ⟨out,h,ho⟩ := rawSolve p he
  unfold rawBudget at h
  obtain ⟨q,k,hq⟩ := separatedTapes (fun i => Fintype.card_pos (α := C i))
    (fun i => (p i).positive) (fun i => (p i).atMostOne) h
  refine ⟨q,k,fun i => ⟨out i,ho i,?_⟩⟩
  obtain ⟨j,hj,v,hv,hs⟩ := hq i
  have hr := rate_one (Fintype.card_pos (α := C i)) (p i).positive (p i).atMostOne
  have ht := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (by positivity) (Nat.cast_le.mpr (p i).structural_le)
    (show (0:ℝ) ≤ ((6673*k:ℕ):ℝ) * rate (Fintype.card (C i)) (p i).ε from
      mul_nonneg (Nat.cast_nonneg _) (by linarith)))
    (show 0 ≤ ((p i).rawInput.length+1:ℝ)^k by positivity)
  refine ⟨j,hj.trans ht,v,hv,fun a ha b hb => ?_⟩
  exact (hs a ha b hb).trans (add_le_add_left (add_le_add_right
    (mul_le_mul_of_nonneg_left ht (by norm_num)) _) _)


/-- Combined estimate with the input-size convention of Theorem 11. -/
theorem rawCombined (he : evaluator p) :
    ∃ (q : Prog) (k : ℕ), ∀ i,
      let w := (p i).rawInput
      let tm := compile q.machine
      let src := setup (q.start, streams w [])
      let d := Fintype.card (C i)
      let T := ((w.length + (p i).rawSize : ℕ):ℝ) ^ (k * rate d (p i).ε)
      ∃ out, (p i).guarantee out ∧ ∃ j : ℕ, (j:ℝ) ≤ T ∧
        ∃ v, tm.Halts j src (setup (v,streams out [])) ∧
          ∀ a ≤ j, ∀ b, tm.run a src = some b →
            (space b.2:ℝ) ≤ w.length + 4*T + 4 := by
  obtain ⟨out,h,ho⟩ := rawSolve p he
  let N := fun i => (p i).rawInput.length + (p i).rawSize
  let u := fun i => (p i).canonical.u
  let m := fun i => Fintype.card (I i)
  let d := fun i => Fintype.card (C i)
  let ε := fun i => (p i).ε
  have hh (i : ι) : solverSize (p i).rawInput (u i) (m i) (d i) ≤ N i :=
    Nat.add_le_add_left (p i).structural_le _
  have hb : Bound (fun i => graphResource (N i) (u i) (m i) (d i) (ε i)) (rawBudget p) :=
    (Bound.base _).mono (fun i => Nat.add_le_add_right (hh i) _)
  have hn (i) := hh i
  simp only [solverSize,structuralSize] at hn
  obtain ⟨q,k,hq⟩ := graphTapes (N := N) (u := u) (m := m) (d := d) (ε := ε)
    (by intro i; have := hn i; omega) (by intro i; have := hn i; omega)
    (by intro i; have := hn i; omega) (fun i => Fintype.card_pos (α := C i))
    (fun i => (p i).positive) (fun i => (p i).atMostOne) (h.relax hb)
  exact ⟨q,k,fun i => ⟨out i,ho i,hq i⟩⟩

end IntervalSums.Machine.Words.Signed
