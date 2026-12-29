/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Storage
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.IntervalCases

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# State space for the rounded packets

There is one family per slot and per role in a slot. At a fixed
distance, the first part stores the full ordered lists above the block.
The second part holds lists at the depths inside the block. The sizes are
capacities. A shorter prescribed list can be padded at the right.

The grid exponent is copied separately for each possible meeting
distance from the current node. An optional bit encodes whether the
origin is one grid length before the local reference.
-/
namespace IntervalSums.Packets
open Finset ListCode Classical
noncomputable section

def len (m k i : ℕ) := Full.resolution m k / 2^i + 1
abbrev Row (m k i : ℕ) := Lists (len m k i) (cells m k)
abbrev Family (m : ℕ) := ∀ k : Fin (Full.cap m),
  (Fin k.val → Row m k 0) × (∀ i : Fin (m-k.val/2+1), Row m k i)

theorem family (m : ℕ) : Fintype.card (Family m) ≤ 2^(574*2^m) := by
  let size (k : ℕ) := Fintype.card (Lists (2^(m-k/2)+1) (cells m k)) ^ k *
    ∏ i ∈ range (m-k/2+1), Fintype.card (Lists (len m k i) (cells m k))
  apply le_trans _ (product_bound m (len m) (fun _ _ _ _ => le_rfl))
  change Fintype.card (Family m) ≤ ∏ k ∈ range (Full.cap m), size k
  rw [← Fin.prod_univ_eq_prod_range size, Fintype.card_pi]
  apply le_of_eq
  refine prod_congr rfl fun k _ => ?_
  unfold size
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_pi,
    ← Fin.prod_univ_eq_prod_range (fun i => Fintype.card (Lists (len m k i) (cells m k)))]
  simp [Row,len,Full.resolution]

/-- At most one grid is needed for each distance to a meeting and
each correction height difference. We overcount using a square array. -/
def digits (n : ℕ) := Nat.clog 2 (5*n+1)+1
abbrev Header (n : ℕ) := Option (Fin (digits n) × Bool)
abbrev Headers (n m : ℕ) := Fin (Full.cap m) → Fin (2*Full.cap m) → Header n
abbrev State (n m : ℕ) := (Fin 96 → Fin 3 → Family m) × Headers n m ×
  (Fin (2*Full.cap m) → Bool) × (Fin (Full.cap m) → Fin 4 → Bool)

private theorem cube_bound (m : ℕ) : (m+1)^3 ≤ 8 * 2^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rcases lt_or_ge m 3 with h|h
    · interval_cases m <;> decide
    rw [pow_succ 2 m]
    have h₁ : 4*(m+1+1) ≤ 5*(m+1) := by omega
    have := Nat.pow_le_pow_left h₁ 3
    rw [mul_pow,mul_pow] at this
    omega

private theorem close_clog {n : ℕ} (hn : 0 < n) :
    2^Nat.clog 2 n ≤ 2*n := by
  by_cases h : 1 < n
  · have hh := Nat.clog_pos (by decide : 1 < 2) h
    have hv := Nat.pow_pred_clog_lt_self 2 h
    rw [Nat.pred_eq_sub_one] at hv
    rw [show Nat.clog 2 n = Nat.clog 2 n - 1 + 1 by omega,pow_succ]
    omega
  · rw [show n = 1 by omega]
    decide

theorem header_bits (n m : ℕ) :
    Fintype.card (Headers n m) ≤ 2 ^ (64*2^m + 512 * digits n) := by
  let L := Nat.clog 2 (digits n)
  have hd : 0 < digits n := Nat.succ_pos _
  have hx : Fintype.card (Header n) ≤ 2^(L+2) := by
    simp only [Header,Fintype.card_option,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    rw [pow_add]
    have h : digits n ≤ 2^L := Nat.le_pow_clog (by decide) _
    omega
  unfold Headers
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  apply (Nat.pow_le_pow_left (Nat.pow_le_pow_left hx _) _).trans
  rw [← pow_mul,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have hh : (L+2)^3 ≤ 32 * digits n := by
    have h := cube_bound (L+1)
    rw [pow_succ 2 L,show L+1+1 = L+2 from rfl] at h
    have he : 2^L ≤ 2*digits n := close_clog hd
    omega
  rw [← mul_assoc]
  change (L+2) * (2*(2*(m+1))) * (2*(m+1)) ≤ _
  rw [show (L+2) * (2*(2*(m+1))) * (2*(m+1)) = 8*((L+2)*(m+1)^2) by ring]
  rcases le_total (L+2) (m+1) with h|h
  · have hg := Nat.mul_le_mul_right ((m+1)^2) h
    have hm := cube_bound m
    rw [show (m+1)^3 = (m+1)*(m+1)^2 by ring] at hm
    omega
  · have hg := Nat.mul_le_mul_left (L+2) (Nat.pow_le_pow_left h 2)
    rw [show (L+2)^3 = (L+2)*(L+2)^2 by ring] at hh
    omega

set_option synthInstance.maxSize 1024
set_option maxRecDepth 3000
theorem state_bits (n m : ℕ) :
    Fintype.card (State n m) ≤ 2 ^ (165388 * 2^m + 512 * digits n) := by
  have hh := header_bits n m
  have hm := family m
  unfold State
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod]
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at hh ⊢
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.pow_le_pow_left hm _) _)
    (Nat.mul_le_mul_right _ hh)).trans
  simp only [← pow_mul,← pow_add,Full.cap]
  apply Nat.pow_le_pow_right (by decide)
  have he : m+1 ≤ 2^m := Nat.lt_two_pow_self
  omega

/- The factor polynomial in n is independent of the requested accuracy. -/
set_option exponentiation.threshold 1024 in
theorem state_size (n m : ℕ) :
    Fintype.card (State n m) ≤ 2 ^ (165388 * 2^m) * (4 * (5*n+1))^512 := by
  apply (state_bits n m).trans
  rw [pow_add,Nat.mul_comm 512,pow_mul 2 (digits n) 512]
  refine Nat.mul_le_mul_left _ ?_
  refine Nat.pow_le_pow_left ?_ _
  unfold digits
  rw [pow_succ 2 (Nat.clog 2 (5*n+1))]
  have := close_clog (show 0 < 5*n+1 by omega)
  omega

end
end IntervalSums.Packets
