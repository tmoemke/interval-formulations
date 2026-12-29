/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.MachineWordsLists
public import IntervalSums.CutSize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Width of the counter-list index in binary logarithms

The table stores expanded vectors. A candidate is identified by its
position in the fixed-size list, and this index is the quantity charged
to the state.
-/
namespace IntervalSums.Machine.Words.Lists
open Lower CutSize

private theorem grid_width {X : ℝ} (hx : 2 ≤ X) {k : ℕ} (hk : k ≤ 12 * X + 1) :
    (CutCode.widthOf k : ℝ) + 1 ≤ 8 * logTwo X := by
  have hw : ((2*k+2:ℕ):ℝ) ≤ (2:ℝ)^5 * X := by push_cast; linarith
  have ht := log2_le (by linarith) hw
  rw [Upper.log_mul (by positivity) (by linarith),Upper.log_dyadic] at ht
  unfold CutCode.widthOf digits
  rw [Nat.cast_add,Nat.cast_one]
  push_cast at ht
  linarith [log_one hx]

theorem width_le (m h K : ℕ) {ρ : ℝ} (hp : 0 < ρ) (hr : ρ ≤ 1) :
    ((2*K * CutCode.rankBits ⌈24 * (K : ℝ) / ρ⌉₊ m h : ℕ) : ℝ) ≤
      18 * K * (logTwo (2*m) + (h+1 : ℝ) * logTwo (2*K/ρ)) := by
  by_cases hk : K = 0
  · simp [hk]
  have hK : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have hx : (2:ℝ) ≤ 2*K/ρ := (le_div_iff₀ hp).mpr (by linarith)

  have hw := grid_width hx (k := ⌈24 * (K : ℝ) / ρ⌉₊) (by
    apply (Nat.ceil_lt_add_one (by positivity)).le.trans
    exact le_of_eq (by ring))
  have hm : ((2*m).log2 : ℝ) ≤ logTwo (2*m) := by
    rcases eq_or_ne m 0 with rfl|hm
    · norm_num [logTwo]
    exact log2_le (u := 2*m) (by exact_mod_cast (show 1 ≤ 2*m by omega)) (by push_cast; rfl)
  have he := log_one hx
  have hh : (h:ℝ) ≤ (h+1 : ℝ) * logTwo (2*K/ρ) :=
    (le_add_of_nonneg_right zero_le_one).trans (le_mul_of_one_le_right (by positivity) he)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  refine le_trans (b := 2 * K * (9 * (logTwo (2*m) + (h+1 : ℝ) * logTwo (2*K/ρ)))) ?_
    (le_of_eq (by ring))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold CutCode.rankBits
  push_cast
  linarith [mul_le_mul_of_nonneg_left hw (show (0:ℝ) ≤ h+1 by positivity),
    (Nat.cast_nonneg _).trans hm]

theorem Input.B_le (i : Input) (hr : i.ρ ≤ 1) :
    (i.B : ℝ) ≤ 18 * i.K *
      (logTwo (2*i.m) + (i.h+1 : ℝ) * logTwo (2*i.K/(i.ρ:ℝ))) := by
  rw [Input.B,width,CutDyadic.precision_eq,Nat.cast_one,div_one]
  exact width_le _ _ _ (by exact_mod_cast i.tolerance) (by exact_mod_cast hr)

/-- The same candidate index per stream, in the product of Corollary 8. -/
theorem joint_width_le (d m h K : ℕ) {ρ : ℝ} (hp : 0 < ρ) (hr : ρ ≤ 1) :
    ((d * (2*K * CutCode.rankBits ⌈24 * (K : ℝ) / ρ⌉₊ m h) : ℕ) : ℝ) ≤
      d * (18 * K * (logTwo (2*m) + (h+1 : ℝ) * logTwo (2*K/ρ))) := by
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (width_le m h K hp hr) (Nat.cast_nonneg _)

open Multitape SumProgram

/-- Theorem 7 with the numerical width and the tape cost in one statement. -/
theorem Input.tapes_width :
    ∃ (p : Prog) (d : ℕ), ∀ i : Input, i.ρ ≤ 1 →
      let tm := compile p.machine
      let src := setup (p.start, streams i.tape [])
      (i.B : ℝ) ≤ 18 * i.K *
        (logTwo (2*i.m) + (i.h+1 : ℝ) * logTwo (2*i.K/(i.ρ:ℝ))) ∧
      CutLists.ListGuarantee i.n i.h i.B (fun v => (i.ω v : ℝ)) i.ρ i.lev i.cap i.a i.b i.values ∧
      ∃ j ≤ (i.budget+2)^d, ∃ q, tm.Halts j src (setup (q,streams i.result [])) ∧
        ∀ a ≤ j, ∀ b, tm.run a src = some b →
          space b.2 ≤ i.tape.length + 4*(i.budget+2)^d + 4 := by
  obtain ⟨p,d,h⟩ := Input.tapes
  exact ⟨p,d,fun i hr => ⟨i.B_le hr,h i⟩⟩

end IntervalSums.Machine.Words.Lists
