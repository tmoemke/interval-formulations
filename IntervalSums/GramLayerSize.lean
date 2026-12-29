/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramStorage

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# State budget for a complete layer

The list of mark counts costs at most the ordinary sparse comparison
envelope, even with its free size parameter set to a constant. Summing
all three families therefore requires only a constant times 2^m bits.
-/
namespace IntervalSums.Upper.NamedKey.GridFit
open Classical Finset
noncomputable section

def envelopeAt (P : ℕ) {m : ℕ} (i : Source m) :=
  (RawRole.allocation (family m) i.2).envelope P i.1

theorem rowBits_le {a : ℕ} (B : Allocation a) (P k : ℕ) :
    rowBits B ≤ B.envelope P k := by
  change 4*B.walks ≤ _
  rw [Allocation.envelope,request,mul_comm 4]
  exact (Nat.mul_le_mul_left _ (show 4 ≤ 36 * Comparison.steps (U P k) + 11 by omega)).trans
    (Nat.le_add_left _ _)

theorem layerBits_le (m P : ℕ) :
    (layerBits m : ℝ) ≤ ((family m).envelopeTables P).bits := by
  have he : layerBits m ≤ ∑ i : Source m, envelopeAt P i :=
    sum_le_sum (fun i _ => rowBits_le _ _ _)
  apply (Nat.cast_le.mpr he).trans
  rw [Fintype.sum_sigma,Tables.bits]
  let g (k : ℕ) := (∑ i, ((family m).up k i).envelope P k) +
    (∑ i : Fin (m+1), ((family m).verify k i).envelope P k) +
    ∑ t : Fin (m+1), ∑ l : Fin (m+1), ((family m).grid k t l).envelope P k
  have hh (k : Fin (Full.cap m)) :
      ∑ i : RawRole m k, envelopeAt P (m := m) ⟨k,i⟩ = g k := by
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type,← add_assoc]
    rfl
  simp_rw [hh]
  rw [Fin.sum_univ_eq_sum_range g,Nat.cast_sum]
  apply sum_le_sum
  intro k _
  simp only [g,Tables.atDistance,AllocationFamily.envelopeTables,Nat.cast_sum,Nat.cast_add]
  rw [Fin.sum_univ_eq_sum_range (fun i => (((family m).verify k i).envelope P k : ℝ)),
    Fin.sum_univ_eq_sum_range
      (fun t => ∑ l : Fin (m+1), (((family m).grid k t l).envelope P k : ℝ))]
  apply le_of_eq
  congr 1
  apply sum_congr rfl
  intro t _
  exact Fin.sum_univ_eq_sum_range (fun l => (((family m).grid k t l).envelope P k : ℝ)) (m+1)

def layerConstant : ℕ := ⌈572000000 * Allocation.price * 68 * rate .one 2 1⌉₊

theorem layerBits_bound (m : ℕ) : layerBits m ≤ layerConstant * 2^m := by
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have hh := Tables.total (p := .one) (n := 2) (Q := 1) zero_lt_one
    ((family m).envelopeTables (moment .one 2 1)) (by unfold Allocation.price; positivity)
    (by norm_num)
  apply ((layerBits_le m _).trans hh).trans
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
    (Nat.le_ceil (572000000 * Allocation.price * 68 * rate .one 2 1)) (by positivity))
private theorem cube_bound (m : ℕ) : (m+1)^3 ≤ 125*2^m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    by_cases hm : m < 4
    · interval_cases m <;> norm_num
    have hh : (m+1+1)^3 ≤ 2*(m+1)^3 := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hm)
      nlinarith [Nat.zero_le (k^3), Nat.zero_le (k^2)]
    exact hh.trans ((Nat.mul_le_mul_left 2 ih).trans (le_of_eq (by ring)))

def packetConstant : ℕ := 16 * (1+640*125 + layerConstant)

theorem packet_bound (m : ℕ) :
    16 * (1 + ExpandedPositions.width 16 m * Full.cap m * 5 + layerBits m) ≤
      packetConstant * 2^m := by
  rw [packetConstant,mul_assoc 16]
  apply Nat.mul_le_mul_left
  rw [Nat.add_mul]
  apply Nat.add_le_add _ (layerBits_bound m)
  rw [Nat.add_mul,one_mul,mul_assoc 640]
  apply Nat.add_le_add (by exact Nat.two_pow_pos m)
  apply le_trans _ (Nat.mul_le_mul_left 640 (cube_bound m))
  unfold ExpandedPositions.width Full.cap
  exact le_of_eq (by ring)

end
end IntervalSums.Upper.NamedKey.GridFit
