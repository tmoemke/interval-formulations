/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramLegalArmJoin

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Arm directions from a retained turn record

The turns below the meeting follow the mask. Since the retained
distance is strictly below the cap, the meeting turn is inspected
and has the other parity. The second color coordinate can therefore
be chosen independently for either end of the arm.
-/
namespace IntervalSums.TurnRead.Physical.Build.Closed.Tally
open Upper Upper.NamedKey RankData

private theorem prefix_mask {x j k : ℕ} {a : Bool}
    (h : x % 2^k = Shift.mask a k) (hle : j ≤ k) :
    x % 2^j = Shift.mask a j := by
  rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hle),h]
  cases a
  · simp [Shift.mask]
  simp only [Shift.mask,↓reduceIte]
  have hp := Nat.two_pow_pos j
  have hk := Nat.two_pow_pos k
  have ht := Nat.mod_lt (2^k - 1) hp
  have hz : ((2^k - 1) % 2^j + 1) % 2^j = 0 := by
    rw [Nat.mod_add_mod,Nat.sub_add_cancel hk,Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 hle)]
  by_cases hc : (2^k - 1) % 2^j + 1 < 2^j
  · rw [Nat.mod_eq_of_lt hc] at hz
    omega
  omega

theorem arm_bit {H u x m : ℕ} (d : Fin (Full.cap m)) (a b : Bool)
    (h : Shift.Records H u (Full.cap m) (x * 2^u) (!a) d.val)
    (i : ℕ) (hi : i < d.val) :
    (x / 2^i) % 2 = Cuts.armBit (Cuts.armSlot d a b (i+1) hi) := by
  rw [Cuts.armSlot_bit]
  obtain ⟨_,_,_,hp,hs⟩ := h
  replace hs := hs.resolve_left d.isLt.ne
  rw [Nat.mul_div_cancel _ (Nat.two_pow_pos u)] at hp hs
  have hl := prefix_mask hp (show i ≤ d.val-1 by omega)
  have he : x % 2^(i+1) = Shift.mask (!a) (i+1) ↔ i+1 ≠ d.val := by
    constructor
    · intro he hi
      rw [hi] at he
      exact hs he
    · intro hne
      exact prefix_mask hp (by omega)
  rw [pow_succ,Nat.mod_mul,hl] at he
  have ht := Nat.two_pow_pos i
  have hb := Nat.mod_lt (x / 2^i) (by decide : 0 < 2)
  rcases (show x / 2^i % 2 = 0 ∨ x / 2^i % 2 = 1 by omega) with hz|hz <;>
    rw [hz] at he ⊢ <;> cases a <;> simp [Shift.mask,pow_succ] at he ⊢ <;> omega

end IntervalSums.TurnRead.Physical.Build.Closed.Tally
