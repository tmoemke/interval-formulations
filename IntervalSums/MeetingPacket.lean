/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Route
public import IntervalSums.Blocks

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Verifying a group from the meeting

Start a single routing procedure at the meeting. It searches for the
boundaries of a candidate descendant and its internal thresholds.
Empty sides, repeated ranks, repeated marks and a block straddled by
a single jump require no special convention.
-/
namespace IntervalSums.Route
open Marks Finset

variable {n H h k i j : ℕ} (X : RankData n H)

/-- Locate a mark by scanning the entire meeting instead of the block. -/
def position (h k j i q ν : ℕ) :=
  let M := X.block (h+k) j
  boundary M.rank M.lo ((X.block h i).threshold q ν) (M.hi + 1)

theorem position_eq (hi : i ∈ X.occupied h) (ha : i / 2^k = j) {q ν : ℕ}
    (hq : 0 < q) (hν : ν ≤ q) :
    position X h k j i q ν = (X.block h i).mark q ν := by
  let M := X.block (h+k) j
  let C := X.block h i
  have hj : j ∈ X.occupied (h+k) := ha ▸ X.ancestor_mem hi k
  obtain ⟨hl,hu⟩ := X.block_nested hi ha
  obtain ⟨hb,hb'⟩ := C.mark_bounds q ν
  apply boundary_eq (hl.trans hb) (hb'.trans (Nat.succ_le_succ hu))
  intro t htl htu
  have ht : t ≤ n := (Nat.le_of_lt_succ htu).trans (X.block_hi ..)
  let a : Fin (n+1) := ⟨t,Nat.lt_succ_of_le ht⟩
  have he : M.rank t = X.r a := X.block_rank hj a
  change M.rank t < C.threshold q ν ↔ t < C.mark q ν
  rw [he]
  have hw : C.origin = i * 2^h := X.block_origin _ _
  have hwd : C.width = 2^h := X.block_width _ _
  by_cases ht₁ : t < C.lo
  · have hh : X.index h a < i := by
      by_contra! hle
      let f : Fin (n+1) := ⟨C.lo,Nat.lt_succ_of_le (C.nonempty.trans (X.block_hi h i))⟩
      have hf : X.index h f = i := (X.mem_block hi f).mp ⟨le_rfl,C.nonempty⟩
      have h' : X.index h a ≤ i := hf ▸ X.index_mono h (show a ≤ f from ht₁.le)
      exact ht₁.not_ge ((X.mem_block hi a).mpr (le_antisymm h' hle)).1
    have hz : X.r a < i * 2^h := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos h)).mp hh
    exact iff_of_true (hz.trans_le (by unfold Block.threshold; rw [hw]; omega)) (ht₁.trans_le hb)
  by_cases ht₂ : C.hi < t
  · have hh : i < X.index h a := by
      by_contra! hle
      let f : Fin (n+1) := ⟨C.hi,Nat.lt_succ_of_le (X.block_hi h i)⟩
      have hf : X.index h f = i := (X.mem_block hi f).mp ⟨C.nonempty,le_rfl⟩
      have h' : i ≤ X.index h a := hf ▸ X.index_mono h (show f ≤ a from ht₂.le)
      exact ht₂.not_ge ((X.mem_block hi a).mpr (le_antisymm hle h')).2
    have hz : (i+1) * 2^h ≤ X.r a := (Nat.le_div_iff_mul_le (Nat.two_pow_pos h)).mp hh
    have hc : ceilDiv (ν*C.width) q ≤ C.width :=
      (ceilDiv_le_iff hq).mpr (Nat.mul_le_mul_right _ hν)
    rw [Nat.succ_mul] at hz
    exact iff_of_false (not_lt.mpr (by unfold Block.threshold; rw [hw]; omega))
      (not_lt.mpr (hb'.trans ht₂))
  have hr : C.rank t = X.r a := X.block_rank hi a
  rw [← hr]
  exact boundary_separates (fun s u hs hsu hu => C.mono _ _ hs hsu (Nat.le_of_lt_succ hu))
    (by omega) (by omega)

/-- Thresholds relative to the meeting, using the offset of the candidate
block as opposed to its absolute rank index. -/
def threshold (h d b ν : ℕ) := b * 2^h + ceilDiv (ν * 2^h) (2^d)

theorem absolute (ha : i / 2^k = j) (d ν : ℕ) :
    (X.block h i).threshold (2^d) ν =
      (X.block (h+k) j).origin + threshold h d (i % 2^k) ν := by
  subst j
  rw [Block.threshold,X.block_origin,X.block_width,X.block_origin,threshold,pow_add]
  have he := congrArg (· * 2^h) (Nat.mod_add_div i (2^k))
  simp only [Nat.add_mul] at he
  rw [← add_assoc,← he] -- normalize only the leading product
  ring

variable {B : Type} (read : ℕ → ℕ → B) (claim : ℕ → B)

theorem meeting (hi : i ∈ X.occupied h) (ha : i / 2^k = j) (d : ℕ) {T : Tree}
    (hv : Tree.Valid (X.block (h+k) j).rank T (h+k) (X.block (h+k) j).lo
      ((X.block (h+k) j).hi+1) (X.block (h+k) j).origin) :
    packet (threshold h d (i % 2^k)) read claim T (k+d) (h+k)
      (X.block (h+k) j).lo ((X.block (h+k) j).hi+1) 0 (range (2^d+1)) ↔
      ∀ ν ≤ 2^d, claim ν = read ν ((X.block h i).mark (2^d) ν) := by
  let M := X.block (h+k) j
  rw [← packet_shift _ _ _ _ _ _ _ _ _ _ M.origin, add_zero]
  have hz (ν) (_ : ν ∈ range (2^d+1)) :
      2^(h+k-(k+d)) ∣ M.origin + threshold h d (i % 2^k) ν - M.origin := by
    rw [Nat.add_sub_cancel_left, show h+k-(k+d) = h-d by omega, threshold]
    have hb := (X.block h i).threshold_aligned (X.block_width h i) d ν
    rw [Block.threshold,Nat.add_sub_cancel_left,X.block_width] at hb
    exact dvd_add (dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (Nat.sub_le _ _)) _) hb
  rw [valid _ _ _ _ _ _ _ _ _ _ hv hz]
  apply forall_congr'
  intro ν
  rw [mem_range,Nat.lt_succ_iff]
  apply forall_congr'
  intro hν
  rw [← position_eq X hi ha (Nat.two_pow_pos d) hν]
  simp only [position,absolute X ha,M]

/-- For an unoccupied candidate both boundary searches return the
same cut. No judgment about occupancy is made from the rounded cells. -/
theorem vacant (hj : j ∈ X.occupied (h+k)) (hi : i ∉ X.occupied h)
    {q ν : ℕ} (hq : 0 < q) (hν : ν ≤ q) :
    position X h k j i q ν = position X h k j i q 0 := by
  let M := X.block (h+k) j
  let C := X.block h i
  have h0 := boundary_bounds (r := M.rank) (z := C.threshold q 0)
    (Nat.le_succ_of_le M.nonempty)
  apply boundary_eq h0.1 h0.2
  intro t hl hu
  let a : Fin (n+1) :=
    ⟨t,Nat.lt_succ_of_le ((Nat.le_of_lt_succ hu).trans (X.block_hi ..))⟩
  have he : M.rank t = X.r a := X.block_rank hj a
  have ht (r : ℕ) (hr : r ≤ q) : M.rank t < C.threshold q r ↔ X.index h a < i := by
    have hc : ceilDiv (r*C.width) q ≤ C.width :=
      (ceilDiv_le_iff hq).mpr (Nat.mul_le_mul_right _ hr)
    have hw : C.origin = i * 2^h := X.block_origin _ _
    have hwd : C.width = 2^h := X.block_width _ _
    unfold Block.threshold
    rw [he,hw]
    rcases lt_or_gt_of_ne (show X.index h a ≠ i from fun e => hi (e ▸ X.index_mem h a)) with hh|hh
    · have hlt : X.r a < i * 2^h := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mp hh
      exact iff_of_true (by omega) hh
    · have hge : (i+1) * 2^h ≤ X.r a := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mp hh
      rw [Nat.succ_mul] at hge
      exact iff_of_false (by omega) (by omega)
  exact (ht ν hν).trans ((ht 0 (Nat.zero_le _)).symm.trans (boundary_separates
    (fun s u hs hsu hu => M.mono _ _ hs hsu (Nat.le_of_lt_succ hu)) hl hu))

theorem occupied_iff (hj : j ∈ X.occupied (h+k)) (ha : i / 2^k = j)
    {q : ℕ} (hq : 0 < q) :
    i ∈ X.occupied h ↔ position X h k j i q 0 < position X h k j i q q := by
  constructor
  · intro hi
    rw [position_eq X hi ha hq (Nat.zero_le _),position_eq X hi ha hq le_rfl,
      Block.mark_zero _ hq,Block.mark_last _ hq]
    exact Nat.lt_succ_of_le (X.block h i).nonempty
  · intro hlt
    by_contra hi
    exact hlt.ne (vacant X hj hi hq le_rfl).symm

end IntervalSums.Route
