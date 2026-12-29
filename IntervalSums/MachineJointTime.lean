/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineJointProject

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Separated time estimate for the joint problem

The polynomial in input bit length is independent of both accuracies.
Only the vector accuracy and the dimension occur in the exponent on
the structural size. The scalar accuracy contributes its own factor.
-/

namespace IntervalSums.Machine.Joint
open Words Dyadic SumProgram Multitape
noncomputable section

def budget (x : Tape) (u m d : Nat) (ε η : Rat) :=
  solverBudget x u m d ε + 2^(2^Enumerate.depth η)

theorem power_le (x : Tape) (u m d : Nat) (ε η : Rat) (hd : 1 ≤ d)
    (he : 0 < ε) (h1 : ε ≤ 1) (hz : 0 < η) (h2 : η ≤ 1) (k : Nat) :
    (((budget x u m d ε η + 2)^k : Nat) : ℝ) ≤
      ((x.length : ℝ)+1)^k * (structuralSize u m d:ℝ) ^ ((6673*k:Nat) * rate d ε) *
        (2:ℝ)^(((2^20*k:Nat):ℝ)/(η:ℝ)) := by
  let L := 2^(2^Enumerate.depth η)
  have hl : 2 ≤ L :=
    (show 2 ≤ 2^1 by decide).trans (Nat.pow_le_pow_right (by decide)
      (show 0 < 2^Enumerate.depth η by positivity))
  have hs : budget x u m d ε η + 2 ≤ (solverBudget x u m d ε + 2)*L := by
    change solverBudget x u m d ε + L + 2 ≤ _
    rw [add_mul,two_mul]
    have := Nat.le_mul_of_pos_right (solverBudget x u m d ε) (show 0 < L by omega)
    omega
  apply (Nat.cast_le.mpr (Nat.pow_le_pow_left hs k)).trans
  rw [Nat.mul_pow,Nat.cast_mul]
  exact mul_le_mul (separated_power_le x u m d ε hd he h1 k)
    (ScalarRaw.expansion_le hz h2 k) (by positivity) (by positivity)

variable {ι : Type} {n : ι → ℕ} {y : ι → Tape}
    {V G Y C I D A S J Z : ι → Type} [∀ i, Fintype (G i)] [∀ i, Fintype (C i)]
    [∀ i, Fintype (I i)] [∀ i, Fintype (D i)] [∀ i, DecidableEq (I i)]
    [∀ i, DecidableEq (C i)] [∀ i, Nonempty (C i)] [∀ i, Nonempty (I i)]
    [∀ i, Fintype (Z i)]
    (p : (i : ι) → Signed (V i) (G i) (Y i) (C i) (I i) (D i) (A i) (n i))
    (a : (i : ι) → Aux (V i) (G i) (S i) (J i) (Z i) (n i))

def source (i : ι) := (a i).input (p i)

def resource (i : ι) := budget (source p a i) (p i).canonical.u (Fintype.card (I i))
  (Fintype.card (C i)) (p i).ε (a i).η

def query (i : ι) := (a i).request (p i).canonical

omit [∀ i, Nonempty (I i)] [∀ i, Fintype (Z i)] in
theorem prepare (he : Signed.evaluator p) :
    PT (resource p a) (source p a) (fun i => (query p a i).input) := by
  let u := fun i => (p i).canonical.u
  let m := fun i => Fintype.card (I i)
  let d := fun i => Fintype.card (C i)
  let ε := fun i => (p i).ε
  have hb : Bound (resource p a) (fun i => solverBudget (source p a i) (u i) (m i) (d i) (ε i)) :=
    (Bound.base _).mono (fun _ => Nat.le_add_right _ _)
  have h := PT.id (hb.trans (budgetShort (source p a) u m d ε))
  unfold source Aux.input at h
  exact requestPT (fun i => (p i).canonical) a he (Signed.canonicalPT p h.left)
    (hb.trans (budgetCount (source p a) u m d ε)) h.right

omit [∀ i, Nonempty (C i)] [∀ i, Nonempty (I i)] [∀ i, Fintype (Z i)] in
theorem size :
    Bound (resource p a) (fun i => 2^(2^Enumerate.depth (query p a i).ε)) :=
  (Bound.base _).mono (fun _ => Nat.le_add_left _ _)

omit [∀ i, DecidableEq (C i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)] in
theorem resource_tapes (h : PT (resource p a) (source p a) y)
    (ho : ∀ i, (a i).goal (p i) (y i)) :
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
  obtain ⟨q,k,hq⟩ := h.tapes
  refine ⟨q,k,fun i => ⟨y i,ho i,?_⟩⟩
  obtain ⟨j,hj,v,hv,hs⟩ := hq i
  have hr := rate_one (Fintype.card_pos (α := C i)) (p i).positive (p i).atMostOne
  have hk := power_le (source p a i) (p i).canonical.u (Fintype.card (I i)) (Fintype.card (C i))
    (p i).ε (a i).η Fintype.card_pos (p i).positive (p i).atMostOne (a i).he (a i).h1 k
  have ht := hk.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (by positivity) (Nat.cast_le.mpr (p i).structural_le)
    (show (0:ℝ) ≤ ((6673*k:ℕ):ℝ) * rate (Fintype.card (C i)) (p i).ε from
      mul_nonneg (Nat.cast_nonneg _) (by linarith))) (by positivity)) (by positivity))
  refine ⟨j,(Nat.cast_le.mpr hj).trans ht,v,hv,fun b hb c hc => ?_⟩
  have hspace := (Nat.cast_le (α := ℝ)).mpr (hs b hb c hc)
  rw [Nat.cast_add,Nat.cast_ofNat,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hspace
  exact hspace.trans (add_le_add_left (add_le_add_right
    (mul_le_mul_of_nonneg_left ht (by norm_num)) _) _)

end
end IntervalSums.Machine.Joint
