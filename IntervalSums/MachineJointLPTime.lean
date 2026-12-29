/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineJointLPInput
public import IntervalSums.MachineGramBudgetTapes

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The two independent factors in the common formulation time -/
namespace IntervalSums.Machine.JointLP
open Words VectorLP Mixed Dyadic Signed.Gram Multitape SumProgram
noncomputable section

def cost (x : Tape) (u m d B n : ℕ) (p : Parameters.Power) (η : ℚ) :=
  VectorBudget.budget x u m d B + GramLP.budget x n p η

theorem power_le (x : Tape) (u m d n : ℕ) (r : Exponent) (ε : ℚ) (p : Parameters.Power) (η : ℚ)
    (hd : 1 ≤ d) (he : 0 < ε) (h1 : ε ≤ 1) (hn : n ≤ x.length + 2)
    (hz : 0 < η) (h2 : η ≤ 1) (k : ℕ) :
    let N := solverSize x u m d
    let B := VectorBudget.widthAt m d u r ε
    let Q := 1/(ε:ℝ)
    (((cost x u m d B n p η + 2)^k:ℕ):ℝ) ≤
      (N:ℝ) ^ ((1668*k:ℕ) * (d*Q*CutSize.factor N d r Q)) *
      Candidates.cappedBound p.real n (x.length+2) (1/(η:ℝ)) (2^20*k) := by
  intro N B Q
  have hN : 2 ≤ N := by unfold N solverSize structuralSize; omega
  have hu : u ≤ N := by unfold N solverSize structuralSize; omega
  have hm : m ≤ N := by unfold N solverSize structuralSize; omega
  have hQ : 1 ≤ Q := (one_le_div (by positivity)).mpr (by exact_mod_cast h1)
  have h := VectorBudget.power_le (x := x) hd hQ (CutSize.factor_one hN hd hQ r)
    (VectorBudget.atDigits r hN hu hm hd he h1) k
  have hh : cost x u m d B n p η + 2 ≤
      (VectorBudget.budget x u m d B + 2) * (GramLP.budget x n p η + 2) := by
    unfold cost
    nlinarith
  apply (Nat.cast_le.mpr (Nat.pow_le_pow_left hh k)).trans
  rw [Nat.mul_pow,Nat.cast_mul]
  exact mul_le_mul h (GramLP.power_le x n p hn hz h2 k) (by positivity) (by positivity)

variable {ι : Type} {n : ι → ℕ} {y : ι → Tape}
    {V G Y C I D A S J Z : ι → Type} [∀ i, Fintype (G i)] [∀ i, Fintype (C i)]
    [∀ i, Fintype (I i)] [∀ i, Nonempty (C i)]
    (p : (i : ι) → Signed (V i) (G i) (Y i) (C i) (I i) (D i) (A i) (n i))
    (a : (i : ι) → Extra (V i) (G i) (S i) (J i) (Z i) (n i))
    (μ : (i : ι) → I i → ℚ) (r : ι → Exponent)

def source (i : ι) := (a i).source (p i) (μ i) (exponent (r i))

def resource (i : ι) := cost (source p a μ r i) (p i).canonical.u (Fintype.card (I i))
  (Fintype.card (C i)) (bits (p i).canonical (r i)) (n i+1) (a i).power (a i).η

omit [∀ i, Fintype (G i)] [∀ i, Fintype (C i)] [∀ i, Fintype (I i)] [∀ i, Nonempty (C i)] in
theorem horizon (i : ι) : n i+1 ≤ (source p a μ r i).length + 2 := by
  have h : (source p a μ r i).length ≤ (source p a μ r i).length + 2 := Nat.le_add_right _ _
  open GramLP.InputSize in
    have hh := items (fst (snd (snd (snd (snd (snd h))))))
    rwa [List.length_finRange] at hh

def time (i : ι) (k : ℕ) :=
  let w := source p a μ r i
  let d := Fintype.card (C i)
  let N := solverSize w (p i).canonical.u (Fintype.card (I i)) d
  let Q := 1/((p i).ε:ℝ)
  (N:ℝ) ^ ((1668*k:ℕ) * (d*Q*CutSize.factor N d (r i) Q)) *
    Candidates.cappedBound (a i).power.real (n i+1) (w.length+2) (1/((a i).η:ℝ)) (2^20*k)

theorem resource_tapes (h : PT (resource p a μ r) (source p a μ r) y) :
    ∃ (q : Prog) (k : ℕ), ∀ i,
      let w := source p a μ r i
      let tm := compile q.machine
      let src := setup (q.start, streams w [])
      let T := time p a μ r i k
      ∃ j : ℕ, (j:ℝ) ≤ T ∧ ∃ v, tm.Halts j src (setup (v,streams (y i) [])) ∧
        ∀ b ≤ j, ∀ c, tm.run b src = some c →
          (space c.2:ℝ) ≤ w.length + 4*T + 4 := by
  obtain ⟨q,k,hq⟩ := h.tapes
  refine ⟨q,k,fun i => ?_⟩
  obtain ⟨j,hj,v,hv,hs⟩ := hq i
  have ht := power_le (source p a μ r i) (p i).canonical.u (Fintype.card (I i))
    (Fintype.card (C i)) (n i+1) (r i) (p i).ε (a i).power (a i).η Fintype.card_pos
    (p i).positive (p i).atMostOne (horizon p a μ r i) (a i).he (a i).h1 k
  refine ⟨j,(Nat.cast_le.mpr hj).trans ht,v,hv,fun b hb c hc => ?_⟩
  have hspace := (Nat.cast_le (α := ℝ)).mpr (hs b hb c hc)
  rw [Nat.cast_add,Nat.cast_ofNat,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hspace
  exact hspace.trans (add_le_add_left (add_le_add_right
    (mul_le_mul_of_nonneg_left ht (by norm_num)) _) _)

end
end IntervalSums.Machine.JointLP
