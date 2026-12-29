/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketState
public import IntervalSums.MeetingPacket
public import IntervalSums.Turns
public import Mathlib.Data.Finset.Sort

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Packing a routed list at any descendant

The header determines the grid. The suffix of the path determines the
index set. Its order is the order of the mark numbers. We pad on the
right with the last possible cell, without transmitting the length.
-/
namespace IntervalSums.Packets
open Marks Finset ListCode
noncomputable section

def unpack {N C : ℕ} (s : Finset ℕ) (v : Lists N C) (i : ℕ) : ℕ :=
  if hi : i ∈ s then
    let j := (s.orderIsoOfFin rfl).symm ⟨i,hi⟩
    if hj : j.val < N then (v.val ⟨j,hj⟩).val else 0
  else 0

theorem pack {s : Finset ℕ} {N C : ℕ} (hC : 0 < C) (hN : s.card ≤ N)
    (f : ℕ → ℕ) (hm : MonotoneOn f (s : Set ℕ)) (hf : ∀ i ∈ s, f i < C) :
    ∃ v : Lists N C, ∀ i ∈ s, unpack s v i = f i := by
  let e := s.orderIsoOfFin rfl
  let v : Fin N → Fin C := fun j =>
    if hj : j.val < s.card then
      ⟨f (e ⟨j.val,hj⟩).val, hf _ (e _).property⟩
    else ⟨C-1,by omega⟩
  have hv : Monotone v := by
    intro i j hij
    apply Fin.le_def.mpr
    unfold v
    have hij' := Fin.le_def.mp hij
    split_ifs with hi hj hj
    · exact hm (e _).property (e _).property (e.monotone (Fin.le_def.mpr hij'))
    · exact Nat.le_sub_one_of_lt (hf _ (e _).property)
    · omega
    · exact le_rfl
  refine ⟨⟨v,hv⟩,fun i hi => ?_⟩
  let j := e.symm ⟨i,hi⟩
  rw [unpack,dif_pos hi]
  dsimp only
  rw [dif_pos (j.isLt.trans_le hN)]
  change (v ⟨j.val,_⟩).val = _
  rw [show v ⟨j.val,j.isLt.trans_le hN⟩ =
      ⟨f (e j).val,hf _ (e j).property⟩ by unfold v; rw [dif_pos j.isLt]]
  simp [j]

def offset (e δ a : ℕ) := (a % 2^δ) * 2^e

def pendingAt (m k e δ a b : ℕ) :=
  let s := range (Full.resolution m k + 1)
  if δ = 0 then s else
    Route.inside (Route.threshold (e+δ-k) (m-k/2) b) s (offset e δ a) (2^e)

theorem below (m k e δ a b : ℕ) :
    pendingAt m k e δ a b ⊆ range (Full.resolution m k + 1) := by
  unfold pendingAt
  dsimp only
  split
  · exact Subset.rfl
  · exact filter_subset _ _

private def unitBlock (h b : ℕ) : Block where
  rank _ := b*2^h
  lo := 0
  hi := 0
  origin := b*2^h
  width := 2^h
  nonempty := le_rfl
  mono _ _ _ _ _ := le_rfl
  bounds _ _ _ := ⟨le_rfl, Nat.lt_add_of_pos_right (Nat.two_pow_pos _)⟩

theorem fits (m k e δ a b : ℕ) :
    (pendingAt m k e δ a b).card ≤ len m k (δ-k) := by
  by_cases hd : δ ≤ k
  · rw [Nat.sub_eq_zero_of_le hd,len,pow_zero,Nat.div_one,← card_range (Full.resolution m k+1)]
    exact card_le_card (below ..)
  have he : 2^(e+δ-k) = 2^(δ-k)*2^e := by rw [← pow_add]; congr 1; omega
  let B := unitBlock (e+δ-k) b
  have hB : B.width = 2^(δ-k)*2^e := he
  have hq : 0 < Full.resolution m k := Nat.two_pow_pos _
  have hx : pendingAt m k e δ a b = B.pending (Full.resolution m k) (offset e δ a) (2^e) := by
    simp only [pendingAt, if_neg (by omega : δ ≠ 0)]
    rfl
  rw [hx]
  rcases le_or_gt B.origin (offset e δ a) with h|h
  · exact B.pending_card_le hq h (Nat.two_pow_pos _) hB
  · have hl : offset e δ a + 2^e ≤ B.origin := by
      change offset e δ a < b*2^(e+δ-k) at h
      change offset e δ a + 2^e ≤ b*2^(e+δ-k)
      rw [he,← Nat.mul_assoc] at h ⊢
      unfold offset at h ⊢
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_right h))
    rw [Route.empty_of_outside _ _ hq (Or.inl hl),card_empty]
    exact Nat.zero_le _

theorem suffix_pending (m k e δ a b K : ℕ) (hd : δ ≤ K) :
    pendingAt m k e δ (Turns.memory K a).val b = pendingAt m k e δ a b := by
  simp only [pendingAt,offset,Turns.suffix hd]

end
end IntervalSums.Packets
