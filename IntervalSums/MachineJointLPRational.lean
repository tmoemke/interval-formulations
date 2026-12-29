/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineJointLPSolve
public import IntervalSums.MachineVectorBudgetRational

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The common formulation with two rational exponents -/
namespace IntervalSums.Machine.JointLP
open CutPaths Words VectorLP Mixed Dyadic Signed.Gram Multitape SumProgram
noncomputable section


open scoped Classical

set_option maxHeartbeats 850000
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

variable {ι : Type} {n : ι → ℕ} {y : ι → Tape}
    {V G Y C I D A S J Z : ι → Type} [∀ i, Fintype (G i)] [∀ i, Fintype (C i)]
    [∀ i, Fintype (I i)] [∀ i, Nonempty (C i)]
    (p : (i : ι) → Signed (V i) (G i) (Y i) (C i) (I i) (D i) (A i) (n i))
    (a : (i : ι) → Extra (V i) (G i) (S i) (J i) (Z i) (n i))
    (μ : (i : ι) → I i → ℚ) (r : ι → Parameters.Power)

def rationalSource (i : ι) := Frame.encode (VectorLP.rationalSource p μ r i) ((a i).extra (p i))

def rationalResource (i : ι) := cost (rationalSource p a μ r i) (p i).canonical.u (Fintype.card (I i))
  (Fintype.card (C i)) (bits (p i).canonical (r i).real) (n i+1) (a i).power (a i).η

omit [∀ i, Fintype (G i)] [∀ i, Fintype (C i)] [∀ i, Fintype (I i)] [∀ i, Nonempty (C i)] in
theorem rationalHorizon (i : ι) : n i+1 ≤ (rationalSource p a μ r i).length + 2 := by
  have h : (rationalSource p a μ r i).length ≤ (rationalSource p a μ r i).length + 2 := Nat.le_add_right _ _
  open GramLP.InputSize in
    have hh := items (fst (snd (snd (snd (snd (snd h))))))
    rwa [List.length_finRange] at hh

def rationalTime (i : ι) (k : ℕ) :=
  let w := rationalSource p a μ r i
  let d := Fintype.card (C i)
  let N := solverSize w (p i).canonical.u (Fintype.card (I i)) d
  let Q := 1/((p i).ε:ℝ)
  (N:ℝ) ^ ((1668*k:ℕ) * (d*Q*CutSize.factor N d (r i).real Q)) *
    Candidates.cappedBound (a i).power.real (n i+1) (w.length+2) (1/((a i).η:ℝ)) (2^20*k)


omit [∀ i, Nonempty (C i)] in
theorem changeInput (h : PT (resource p a μ (fun i => (r i).real))
    (source p a μ (fun i => (r i).real)) y) :
    PT (rationalResource p a μ r) (rationalSource p a μ r) y := by
  let R := rationalResource p a μ r
  let src := rationalSource p a μ r
  have hr := Bound.base R
  have h₀ : Short R src := hr.mono (by
    intro i
    unfold R src rationalResource cost VectorBudget.budget Dyadic.solverSize
    omega)
  have f := PT.id h₀
  unfold src rationalSource VectorLP.rationalSource at f
  have g : PT R src (source p a μ (fun i => (r i).real)) :=
    ((VectorLP.power_pt r f.left.left).pair f.left.right).pair f.right
  apply g.comp
  apply h.relax
  have hb : Bound R (fun i => GramLP.expansion (n i+1) (a i).power (a i).η) :=
    hr.mono fun i =>
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_add_left _ _)
  have hv := (g.output.inc 2).mul hb
  apply ((g.output.add hr).add hv).mono
  intro i
  unfold R rationalResource resource cost VectorBudget.budget Dyadic.solverSize GramLP.budget
  dsimp only
  omega

theorem rationalResource_tapes (h : PT (rationalResource p a μ r) (rationalSource p a μ r) y) :
    ∃ (q : Prog) (k : ℕ), ∀ i,
      let w := rationalSource p a μ r i
      let tm := compile q.machine
      let src := setup (q.start, streams w [])
      let T := rationalTime p a μ r i k
      ∃ j : ℕ, (j:ℝ) ≤ T ∧ ∃ v, tm.Halts j src (setup (v,streams (y i) [])) ∧
        ∀ b ≤ j, ∀ c, tm.run b src = some c →
          (space c.2:ℝ) ≤ w.length + 4*T + 4 := by
  obtain ⟨q,k,hq⟩ := h.tapes
  refine ⟨q,k,fun i => ?_⟩
  obtain ⟨j,hj,v,hv,hs⟩ := hq i
  have ht := power_le (rationalSource p a μ r i) (p i).canonical.u (Fintype.card (I i))
    (Fintype.card (C i)) (n i+1) (r i).real (p i).ε (a i).power (a i).η Fintype.card_pos
    (p i).positive (p i).atMostOne (rationalHorizon p a μ r i) (a i).he (a i).h1 k
  refine ⟨j,(Nat.cast_le.mpr hj).trans ht,v,hv,fun b hb c hc => ?_⟩
  have hspace := (Nat.cast_le (α := ℝ)).mpr (hs b hb c hc)
  rw [Nat.cast_add,Nat.cast_ofNat,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hspace
  exact hspace.trans (add_le_add_left (add_le_add_right
    (mul_le_mul_of_nonneg_left ht (by norm_num)) _) _)


variable [∀ i, DecidableEq (C i)] [∀ i, Fintype (V i)] [∀ i, Fintype (D i)]
    [∀ i, Fintype (Y i)] [∀ i, Nonempty (I i)] [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)]
    [∀ i, Fintype (Z i)] (hν : ∀ i j, 0 < (a i).ν j)

theorem rationalTapesOfReaders (he : Signed.evaluator p) (hf : evaluator a)
    (hμ : ∀ i j, 0 < μ i j) (hs : ∀ i, ∑ j, μ i j = 1)
    (ht : ∀ i, ∑ j, (a i).ν j = 1) (hn : ∀ i, 1 ≤ n i)
    (hr : Readers p a (fun i => (r i).real) hν) :
    ∃ (q : Prog) (k v : ℕ), ∀ i,
      let w := rationalSource p a μ r i
      let tm := compile q.machine
      let src := setup (q.start, streams w [])
      let T := rationalTime p a μ r i k
      ∃ out, Output p a μ (fun i => (r i).real) hν v i out ∧ ∃ j : ℕ, (j:ℝ) ≤ T ∧
        ∃ g, tm.Halts j src (setup (g,streams out [])) ∧
          ∀ b ≤ j, ∀ c, tm.run b src = some c →
            (space c.2:ℝ) ≤ w.length + 4*T + 4 := by
  obtain ⟨out,v,h,ho⟩ := solve p a μ (fun i => (r i).real) hν he hf hμ hs ht hn hr
  obtain ⟨q,k,hq⟩ := rationalResource_tapes p a μ r (changeInput p a μ r h)
  exact ⟨q,k,v,fun i => ⟨out i,ho i,hq i⟩⟩

end
end IntervalSums.Machine.JointLP
