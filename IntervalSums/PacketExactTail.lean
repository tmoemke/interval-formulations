/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketExactSelection

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Discarded and unit-resolution incidences are paid by the shift penalty

When the penalty at the cut is less than 36, every direction with an
occupied adjacent block has a positive lookup of resolution at least two.
-/
namespace IntervalSums.Shift
open Upper.NamedKey.PatternRoles
noncomputable section

private theorem adjacent_mask {x y : ℕ} {a : Bool}
    (hne : if a then x+1 = y else y+1 = x) (t : ℕ) :
    x / 2^t ≠ y / 2^t ↔ x % 2^t = mask a t := by
  have he (j : ℕ) : j / 2^t ≠ (j+1) / 2^t ↔ 2^t ∣ j+1 := by
    by_cases h : 2^t ∣ j+1
    · rw [Nat.succ_div_of_dvd h]
      exact iff_of_true (Nat.ne_of_lt (Nat.lt_succ_self _)) h
    · rw [Nat.succ_div_of_not_dvd h]
      exact iff_of_false (fun h => h rfl) h
  cases a
  · change y+1 = x at hne
    subst x
    rw [ne_comm,he,Nat.dvd_iff_mod_eq_zero]
    rfl
  change x+1 = y at hne
  subst y
  rw [he]
  exact (Nat.mod_eq_sub_iff (Nat.zero_lt_one) (Nat.two_pow_pos t)).symm

theorem adjacent_record {H h K x r : ℕ} {a : Bool} (hk : 0 < K)
    (hh : h ≤ H+1) (hx : x / 2^(H+1-h) = 0) (hr : r < 2^(H+1))
    (hne : if a then r/2^h+1 = x else x+1 = r/2^h) :
    ∃ k, Records H h K r a k := by
  have hroot : Joined (r/2^h) x x (H+1-h) := by
    refine ⟨?_,rfl⟩
    rw [Nat.div_div_eq_div_mul,← pow_add,Nat.add_sub_of_le hh,Nat.div_eq_of_lt hr,hx]
  let d := meeting (r/2^h) x x (H+1-h)
  obtain ⟨hb,he,hs⟩ := meeting_spec hroot
  change d ≤ _ at hb
  change Joined _ _ _ d at he
  have hd : 0 < d := by
    by_contra! h
    have hc := he.1
    rw [show d = 0 by omega,pow_zero,Nat.div_one,Nat.div_one] at hc
    split_ifs at hne <;> omega
  let k := min d K
  refine ⟨k,by omega,by omega,by omega,(adjacent_mask hne _).mp ?_,?_⟩
  · exact fun h => hs _ (show k-1 < d by omega) ⟨h,rfl⟩
  · by_cases hc : k = K
    · exact .inl hc
    refine .inr fun hu => (adjacent_mask hne _).mpr hu ?_
    rw [show k = d by omega]
    exact he.1

theorem kept_neighbor {H h x r m : ℕ} {a : Bool}
    (hh : h ≤ H+1) (hx : x / 2^(H+1-h) = 0) (hr : r < 2^(H+1))
    (hne : if a then r/2^h+1 = x else x+1 = r/2^h)
    (hp : penalty H h (Full.cap m) r (2^m) < 36) :
    let d := lookup H m h (Turns.memory _ (r/2^h)) a
    0 < d.val ∧ d.val / 2 < m := by
  obtain ⟨k,hr⟩ := adjacent_record (by unfold Full.cap; omega : 0 < Full.cap m) hh hx hr hne
  have he := (le_penalty (by positivity) (Or.inr ⟨a,hr⟩)).trans_lt hp
  have hm : k/2 < m := by
    by_contra! h
    have h₀ := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h
    rw [div_lt_iff₀ (by positivity : (0:ℝ) < 2^m)] at he
    linarith
  let j : Fin (Full.cap m) := ⟨k,by unfold Full.cap; omega⟩
  dsimp only
  rw [lookup_record j hr]
  exact ⟨hr.1,hm⟩

end
end IntervalSums.Shift


