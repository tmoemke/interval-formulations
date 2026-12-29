/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineGramBudgetRate

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Time and space of the scalar LP tape computation -/

namespace IntervalSums.Machine.GramLP
open Lower Upper Signed.Gram Signed.Gram.Parameters SumProgram Multitape

theorem power_le (x : Tape) (n : ℕ) (p : Power) {ε : ℚ}
    (hn : n ≤ x.length + 2) (he : 0 < ε) (h1 : ε ≤ 1) (k : ℕ) :
    (((budget x n p ε + 2)^k:ℕ):ℝ) ≤
      Candidates.cappedBound p.real n (x.length+2) (1/(ε:ℝ)) (2^20*k) := by
  let a := 1/(ε:ℝ) * rate p.real n (1/(ε:ℝ))
  have hQ : 1 ≤ 1/(ε:ℝ) :=
    (one_le_div (by positivity)).mpr (by exact_mod_cast h1)
  have hc : 2 ≤ budget x n p ε :=
    (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ (by unfold expansion; positivity))
  have hb : budget x n p ε + 2 ≤ (budget x n p ε)^2 := by nlinarith
  have ht := expansion_bounds n p he h1
  apply (Nat.cast_le.mpr (Nat.pow_le_pow_left hb k)).trans
  apply le_trans _ (cap_budget p.real (2^20*k) (Nat.le_add_left _ _) hn hQ)
  rw [← pow_mul,budget,Nat.cast_pow,Nat.cast_mul,mul_pow,mul_comm]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · apply (pow_le_pow_left₀ (by positivity) ht.2 (2*k)).trans_eq
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    push_cast
    ring
  exact pow_le_pow_right₀ (by push_cast; linarith) (Nat.mul_le_mul_right _ (by decide))

variable {ι : Type} {x y : ι → Tape} {n : ι → ℕ} {p : ι → Power} {ε : ι → ℚ}

theorem tapes (hn : ∀ i, n i ≤ (x i).length+2) (he : ∀ i, 0 < ε i) (h1 : ∀ i, ε i ≤ 1)
    (h : PT (fun i => budget (x i) (n i) (p i) (ε i)) x y) :
    ∃ (q : Prog) (k : Nat), ∀ i,
      let tm := compile q.machine
      let src := setup (q.start, streams (x i) [])
      let T := Candidates.cappedBound (p i).real (n i) ((x i).length+2) (1/(ε i:ℝ)) k
      ∃ j : Nat, (j:ℝ) ≤ T ∧ ∃ v, tm.Halts j src (setup (v,streams (y i) [])) ∧
        ∀ a ≤ j, ∀ b, tm.run a src = some b →
          (space b.2:ℝ) ≤ (x i).length + 4*T + 4 := by
  obtain ⟨q,k,hq⟩ := h.tapes
  refine ⟨q,2^20*k,fun i => ?_⟩
  obtain ⟨j,hj,v,hv,hs⟩ := hq i
  have ht := power_le (x i) (n i) (p i) (hn i) (he i) (h1 i) k
  refine ⟨j,(Nat.cast_le.mpr hj).trans ht,v,hv,fun a ha b hb => ?_⟩
  have hspace := (Nat.cast_le (α := ℝ)).mpr (hs a ha b hb)
  rw [Nat.cast_add,Nat.cast_ofNat,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hspace
  exact hspace.trans (add_le_add_left (add_le_add_right
    (mul_le_mul_of_nonneg_left ht (by norm_num)) _) _)

end IntervalSums.Machine.GramLP
