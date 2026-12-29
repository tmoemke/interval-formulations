/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineDyadicGenerate

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# From a polynomial tape bound to the signed-objective exponent

For N at least the input length, the number of slots and the number of
queries, take N plus the number of candidate strings as the resource.
The latter is used only in the proof. A uniform polynomial in this
quantity has the form claimed for the signed objective in Theorem 11.
-/

namespace IntervalSums.Machine.Dyadic
open CutSize CutLocal Lower SumProgram Multitape

variable {N u m d : Nat} {ε : Rat}

/-- One index ranges over at most the graph budget. -/
theorem list_bound (hN : 2 ≤ N) (hu : u ≤ N) (hm : m ≤ N)
    (hd : 1 ≤ d) (he : 0 < ε) (h1 : ε ≤ 1) :
    ((2 ^ signedWidth m d u ε : Nat) : ℝ) ≤ signedBudget N d (1/(ε:ℝ)) := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have hr := signed_rows (C := Fin d) (G := Unit) (n := 0)
    hN hu hm (by omega) (by simp; omega) he h1
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,card_state,← sq,
    Nat.one_mul,Nat.zero_add] at hr
  let a := (u+1)*2^signedWidth m d u ε
  have ha : 2^signedWidth m d u ε ≤ a := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hw : a ≤ a^d := Nat.le_self_pow (by omega) _
  have hx : a^d ≤ (a^d)^2 := Nat.le_self_pow (by decide) _
  exact (Nat.cast_le.mpr (ha.trans (hw.trans hx))).trans
    ((le_add_of_nonneg_right zero_le_one).trans hr)

noncomputable def rate (d : Nat) (ε : Rat) : ℝ :=
  d * (1/(ε:ℝ)) * logTwo (2*d*(1/(ε:ℝ)))

def resource (N u m d : Nat) (ε : Rat) := N + 2^signedWidth m d u ε

theorem rate_one (hd : 1 ≤ d) (he : 0 < ε) (h1 : ε ≤ 1) : 1 ≤ rate d ε := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hQ : 1 ≤ 1/(ε:ℝ) := (one_le_div (by exact_mod_cast he)).mpr (by exact_mod_cast h1)
  have h := one_le_mul_of_one_le_of_one_le hd' hQ
  exact one_le_mul_of_one_le_of_one_le h (log_one (by linarith))


theorem resource_le (hN : 2 ≤ N) (hu : u ≤ N) (hm : m ≤ N)
    (hd : 1 ≤ d) (he : 0 < ε) (h1 : ε ≤ 1) :
    ((resource N u m d ε + 2 : Nat):ℝ) ≤ (N:ℝ) ^ (6672 * rate d ε) := by
  let a := (N:ℝ) ^ (6670 * rate d ε)
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hn : (1:ℝ) ≤ N := by linarith
  have hr := rate_one hd he h1
  have ha : (N:ℝ) ≤ a :=
    (Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hn (by linarith))
  have hl : ((2 ^ signedWidth m d u ε : Nat):ℝ) ≤ a := list_bound hN hu hm hd he h1
  have hp : (0:ℝ) < N := by linarith
  unfold resource
  rw [Nat.cast_add,Nat.cast_ofNat,Nat.cast_add]
  calc
    _ ≤ 3*a := by linarith
    _ ≤ (N:ℝ)^2 * a := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    _ = (N:ℝ)^((2:Nat) + 6670 * rate d ε) := by rw [Real.rpow_add hp,Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn (by push_cast; linarith)

theorem power_le (hN : 2 ≤ N) (hu : u ≤ N) (hm : m ≤ N)
    (hd : 1 ≤ d) (he : 0 < ε) (h1 : ε ≤ 1) (k : Nat) :
    (((resource N u m d ε + 2)^k : Nat):ℝ) ≤
      (N:ℝ) ^ ((6672*k:Nat) * rate d ε) := by
  rw [Nat.cast_pow]
  apply (pow_le_pow_left₀ (by positivity) (resource_le hN hu hm hd he h1) k).trans_eq
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _),Nat.cast_mul,Nat.cast_ofNat]
  congr 1
  ring


/-- The uniform degree may absorb any fixed number of polynomial
preprocessing passes. Every run prefix satisfies the displayed space
bound on the four ordinary tapes. -/
theorem signedTapes {ι : Type} {N u m d : ι → Nat} {ε : ι → Rat} {x y : ι → Tape}
    (hN : ∀ i, 2 ≤ N i) (hu : ∀ i, u i ≤ N i) (hm : ∀ i, m i ≤ N i)
    (hd : ∀ i, 1 ≤ d i) (he : ∀ i, 0 < ε i) (h1 : ∀ i, ε i ≤ 1)
    (h : PT (fun i => resource (N i) (u i) (m i) (d i) (ε i)) x y) :
    ∃ (p : Prog) (k : Nat), ∀ i,
      let tm := compile p.machine
      let src := setup (p.start, streams (x i) [])
      let T := (N i:ℝ) ^ (k * rate (d i) (ε i))
      ∃ j : Nat, (j:ℝ) ≤ T ∧ ∃ q, tm.Halts j src (setup (q,streams (y i) [])) ∧
        ∀ a ≤ j, ∀ b, tm.run a src = some b →
          (space b.2:ℝ) ≤ (x i).length + 4*T + 4 := by
  obtain ⟨p,k,hp⟩ := h.tapes
  refine ⟨p,6672*k,fun i => ?_⟩
  obtain ⟨j,hj,q,hq,hs⟩ := hp i
  have ht := power_le (hN i) (hu i) (hm i) (hd i) (he i) (h1 i) k
  refine ⟨j,(Nat.cast_le.mpr hj).trans ht,q,hq,fun a ha b hb => ?_⟩
  have hspace := (Nat.cast_le (α := ℝ)).mpr (hs a ha b hb)
  rw [Nat.cast_add,Nat.cast_ofNat,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hspace
  exact hspace.trans (add_le_add_left (add_le_add_right
    (mul_le_mul_of_nonneg_left ht (by norm_num)) _) _)

end IntervalSums.Machine.Dyadic
