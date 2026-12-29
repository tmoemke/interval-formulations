/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Enumerate
public import IntervalSums.Ordinary

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Enumerating ordinary gaps by leading digits

The candidates use one exponent and one mantissa. A nonzero
exponent requires a full mantissa. This makes the representation
unique without testing equality of pairs of outputs.
-/
namespace IntervalSums.Enumerate
open Truncation Ordinary

namespace Gap

variable {D H : ℕ}

abbrev Code (D H : ℕ) := Fin (H+2) × Fin (2^D)

def value (p : Code D H) := p.2.val * 2^p.1.val

def valid (p : Code D H) : Prop :=
  value p < 2^(H+1) ∧ (p.1.val = 0 ∨ 2^(D-1) ≤ p.2.val)

instance (p : Code D H) : Decidable (valid p) := by unfold valid; infer_instance

private theorem leading (hD : 0 < D) (p : Code D H) (h : valid p) :
    shift D (value p) = p.1.val := by
  rcases h.2 with he | he
  · have hb : value p < 2^D := by simpa only [value,he,pow_zero,mul_one] using p.2.isLt
    rw [he,shift]
    by_cases hz : value p = 0
    · rw [hz,Nat.log_zero_right]
      omega
    · have := Nat.log_lt_of_lt_pow hz hb
      omega
  · have hl : 2^(D-1+p.1.val) ≤ value p := by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ he
    have hu : value p < 2^(D-1+p.1.val+1) := by
      rw [show D-1+p.1.val+1 = D+p.1.val by omega,pow_add]
      exact (Nat.mul_lt_mul_right (Nat.two_pow_pos _)).mpr p.2.isLt
    rw [shift,Nat.log_eq_of_pow_le_of_lt_pow hl hu]
    omega

theorem valid_mem (hD : 0 < D) (p : Code D H) (h : valid p) :
    value p ∈ alphabet D H := by
  refine Finset.mem_image.mpr ⟨value p,Finset.mem_range.mpr h.1,?_⟩
  rw [tau,leading hD p h,value,Nat.mul_div_cancel _ (Nat.two_pow_pos _)]

def decode (hD : 0 < D) (p : Code D H) : Option (Gap D H) :=
  if h : valid p then some ⟨value p,valid_mem hD p h⟩ else none

private theorem decoded (hD : 0 < D) (p : Code D H) (v : Gap D H)
    (h : decode hD p = some v) :
    p.1.val = shift D v.val ∧ p.2.val = v.val / 2^p.1.val := by
  unfold decode at h
  split at h
  · rename_i hp
    cases h
    exact ⟨(leading hD p hp).symm,(Nat.mul_div_cancel _ (Nat.two_pow_pos _)).symm⟩
  contradiction

theorem unique (hD : 0 < D) (p q : Code D H) (v : Gap D H)
    (hp : decode hD p = some v) (hq : decode hD q = some v) : p = q := by
  obtain ⟨hi,hj⟩ := decoded hD p v hp
  obtain ⟨hi',hj'⟩ := decoded hD q v hq
  rw [hi] at hj
  rw [hi'] at hj'
  exact Prod.ext (Fin.ext (hi.trans hi'.symm)) (Fin.ext (hj.trans hj'.symm))

theorem complete (hD : 0 < D) (v : Gap D H) :
    ∃ p : Code D H, decode hD p = some v := by
  obtain ⟨x,hx,hv⟩ := Finset.mem_image.mp v.property
  have hx' := Finset.mem_range.mp hx
  have hi : shift D x < H+2 := by
    unfold shift
    by_cases hz : x = 0
    · rw [hz,Nat.log_zero_right]
      omega
    · have := Nat.log_lt_of_lt_pow hz hx'
      omega
  have hj : x / 2^shift D x < 2^D := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add]
    apply (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x).trans_le
    exact Nat.pow_le_pow_right (by decide) (by unfold shift; omega)
  let p : Code D H := (⟨_,hi⟩,⟨_,hj⟩)
  have hp : valid p := by
    refine ⟨(tau_le D x).trans_lt hx',?_⟩
    change shift D x = 0 ∨ 2^(D-1) ≤ x / 2^shift D x
    by_cases hz : x = 0
    · left
      rw [shift,hz,Nat.log_zero_right]
      omega
    by_cases ht : shift D x = 0
    · exact Or.inl ht
    right
    rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _),← pow_add,
      show D-1+shift D x = Nat.log 2 x by unfold shift at *; omega]
    exact Nat.pow_log_le_self _ hz
  exact ⟨p,(dif_pos hp).trans (congrArg some (Subtype.ext hv))⟩

end Gap

def gaps {D : ℕ} (H : ℕ) (hD : 0 < D) : Enumeration (Gap D H) :=
  ((Enumeration.fins (H+2)).prod (Enumeration.fins (2^D))).filterMap
    (Gap.decode hD) (Gap.unique hD) (Gap.complete hD)

theorem gaps_visits {D : ℕ} (H : ℕ) (hD : 0 < D) :
    (gaps H hD).visits = H+2 + 2^D + 2*((H+2)*2^D) := by
  simp only [gaps,Enumeration.filterMap,Enumeration.prod,Enumeration.fins,
    List.length_product,List.length_finRange]
  ring

theorem gaps_bound {D : ℕ} (H : ℕ) (hD : 0 < D) :
    (gaps H hD).entries.length ≤ (H+2)*2^D ∧
    (gaps H hD).visits ≤ 4*((H+2)*2^D) := by
  refine ⟨?_,?_⟩
  · rw [Enumeration.length,Fintype.card_coe]
    exact tau_card hD H
  rw [gaps_visits]
  have h := Nat.le_mul_of_pos_right (H+2) (Nat.two_pow_pos D)
  have := Nat.le_mul_of_pos_left (2^D) (show 0 < H+2 by omega)
  omega

end IntervalSums.Enumerate
