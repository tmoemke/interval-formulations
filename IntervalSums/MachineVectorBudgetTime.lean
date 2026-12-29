/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineVectorBudgetBits

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Tape time for the vector formulation

A polynomial in the actual tape length and the number of expanded
vertices has a uniform degree. The exponent in the size theorem
therefore also applies to the time and the space of every run prefix.
-/

namespace IntervalSums.Machine.VectorBudget
open CutSize CutLocal Lower SumProgram Multitape Dyadic

theorem budget_le {x : Tape} {u m d B : Nat} {Q t : ℝ} (hd : 1 ≤ d)
    (hQ : 1 ≤ Q) (ht : 1 ≤ t) (hB : Digits (solverSize x u m d) B Q t) :
    ((budget x u m d B + 2:Nat):ℝ) ≤
      (solverSize x u m d:ℝ) ^ (1668 * (d*Q*t)) := by
  let N := solverSize x u m d
  have hN : 2 ≤ N := by unfold N solverSize structuralSize; omega
  have hu : u ≤ N := by unfold N solverSize structuralSize; omega
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hr := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hd' hQ) ht
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hn : (1:ℝ) ≤ N := by linarith
  let a := (N:ℝ) ^ (1666 * (d*Q*t))
  have hs : ((((u+1)*2^B)^d:Nat):ℝ) ≤ a := by
    have hh := states (Fin d) hN hu hQ ht hB
    rw [card_state,Fintype.card_fin] at hh
    exact hh
  have ha : (N:ℝ) ≤ a :=
    (Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hn (by linarith))
  change ((N + ((u+1)*2^B)^d + 2:Nat):ℝ) ≤ (N:ℝ) ^ _
  rw [Nat.cast_add,Nat.cast_ofNat,Nat.cast_add]
  calc
    _ ≤ 3*a := by linarith
    _ ≤ (N:ℝ)^2 * a := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    _ = (N:ℝ)^((2:Nat) + 1666 * (d*Q*t)) := by
      rw [Real.rpow_add (by linarith),Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn (by push_cast; linarith)

theorem power_le {x : Tape} {u m d B : Nat} {Q t : ℝ} (hd : 1 ≤ d)
    (hQ : 1 ≤ Q) (ht : 1 ≤ t) (hB : Digits (solverSize x u m d) B Q t) (k : Nat) :
    (((budget x u m d B + 2)^k:Nat):ℝ) ≤
      (solverSize x u m d:ℝ) ^ ((1668*k:Nat) * (d*Q*t)) := by
  rw [Nat.cast_pow]
  apply (pow_le_pow_left₀ (by positivity) (budget_le hd hQ ht hB) k).trans_eq
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _),Nat.cast_mul,Nat.cast_ofNat]
  congr 1
  ring


variable {ι : Type} {x y : ι → Tape} {u m d q B : ι → Nat} {ε : ι → Rat}

theorem tapes {t : ι → ℝ} (hd : ∀ i, 1 ≤ d i)
    (he : ∀ i, 0 < ε i) (h1 : ∀ i, ε i ≤ 1) (ht : ∀ i, 1 ≤ t i)
    (hb : ∀ i, Digits (solverSize (x i) (u i) (m i) (d i)) (B i) (1/(ε i:ℝ)) (t i))
    (h : PT (fun i => budget (x i) (u i) (m i) (d i) (B i)) x y) :
    ∃ (p : Prog) (k : Nat), ∀ i,
      let tm := compile p.machine
      let src := setup (p.start, streams (x i) [])
      let T := (solverSize (x i) (u i) (m i) (d i):ℝ) ^ (k * (d i * (1/(ε i:ℝ)) * t i))
      ∃ j : Nat, (j:ℝ) ≤ T ∧ ∃ v, tm.Halts j src (setup (v,streams (y i) [])) ∧
        ∀ a ≤ j, ∀ b, tm.run a src = some b →
          (space b.2:ℝ) ≤ (x i).length + 4*T + 4 := by
  obtain ⟨p,k,hp⟩ := h.tapes
  refine ⟨p,1668*k,fun i => ?_⟩
  obtain ⟨j,hj,v,hv,hs⟩ := hp i
  have hQ : 1 ≤ 1/(ε i:ℝ) := (one_le_div (by exact_mod_cast he i)).mpr (by exact_mod_cast h1 i)
  have hh := power_le (hd i) hQ (ht i) (hb i) k
  refine ⟨j,(Nat.cast_le.mpr hj).trans hh,v,hv,fun a ha b hb => ?_⟩
  have hspace := (Nat.cast_le (α := ℝ)).mpr (hs a ha b hb)
  rw [Nat.cast_add,Nat.cast_ofNat,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hspace
  exact hspace.trans (add_le_add_left (add_le_add_right
    (mul_le_mul_of_nonneg_left hh (by norm_num)) _) _)


theorem branchTapes (hd : ∀ i, 1 ≤ d i) (hq : ∀ i, 1 ≤ q i)
    (he : ∀ i, 0 < ε i) (h1 : ∀ i, ε i ≤ 1)
    (hB : ∀ i, B i = width (m i) (d i) (u i) (q i) (ε i))
    (h : PT (fun i => budget (x i) (u i) (m i) (d i) (B i)) x y) :
    ∃ (p : Prog) (k : Nat), ∀ i,
      let tm := compile p.machine
      let src := setup (p.start, streams (x i) [])
      let N := solverSize (x i) (u i) (m i) (d i)
      let T := (N:ℝ) ^ (k * (d i * (1/(ε i:ℝ)) *
        min (term (d i) (q i) (1/(ε i:ℝ))) (logTwo N)))
      ∃ j : Nat, (j:ℝ) ≤ T ∧ ∃ v, tm.Halts j src (setup (v,streams (y i) [])) ∧
        ∀ a ≤ j, ∀ b, tm.run a src = some b →
          (space b.2:ℝ) ≤ (x i).length + 4*T + 4 := by
  let N := fun i => solverSize (x i) (u i) (m i) (d i)
  have hn (i) : 2 ≤ N i := by unfold N solverSize structuralSize; omega
  have hu (i) : u i ≤ N i := by unfold N solverSize structuralSize; omega
  have hm (i) : m i ≤ N i := by unfold N solverSize structuralSize; omega
  have hQ (i) : 1 ≤ 1/(ε i:ℝ) :=
    (one_le_div (by exact_mod_cast he i)).mpr (by exact_mod_cast h1 i)
  refine tapes (t := fun i => min (term (d i) (q i) (1/(ε i:ℝ))) (logTwo (N i)))
    hd he h1 (fun i => le_min (term_one (hd i) (hQ i)) (log_input (hn i))) ?_ h
  intro i
  rw [hB i]
  exact selected_digits (hn i) (hu i) (hm i) (hd i) (hq i) (he i) (h1 i)

theorem uniformTapes (hd : ∀ i, 1 ≤ d i) (he : ∀ i, 0 < ε i) (h1 : ∀ i, ε i ≤ 1)
    (hB : ∀ i, B i = uniformWidth (u i) (ε i))
    (h : PT (fun i => budget (x i) (u i) (m i) (d i) (B i)) x y) :
    ∃ (p : Prog) (k : Nat), ∀ i,
      let tm := compile p.machine
      let src := setup (p.start, streams (x i) [])
      let N := solverSize (x i) (u i) (m i) (d i)
      let T := (N:ℝ) ^ (k * (d i * (1/(ε i:ℝ)) * logTwo N))
      ∃ j : Nat, (j:ℝ) ≤ T ∧ ∃ v, tm.Halts j src (setup (v,streams (y i) [])) ∧
        ∀ a ≤ j, ∀ b, tm.run a src = some b →
          (space b.2:ℝ) ≤ (x i).length + 4*T + 4 := by
  let N := fun i => solverSize (x i) (u i) (m i) (d i)
  have hn (i) : 2 ≤ N i := by unfold N solverSize structuralSize; omega
  have hu (i) : u i ≤ N i := by unfold N solverSize structuralSize; omega
  refine tapes (t := fun i => logTwo (N i))
    hd he h1 (fun i => log_input (hn i)) ?_ h
  intro i
  rw [hB i]
  exact uniform_digits (hn i) (hu i) (he i) (h1 i)

end IntervalSums.Machine.VectorBudget
