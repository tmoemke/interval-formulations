/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Blocks

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# The two arms below a meeting of adjacent rank blocks

The last physical boundary on the left and the first on the right
coincide all the way up to the split. Ties in the ranks are allowed.
-/
namespace IntervalSums.RankData
open Finset
noncomputable section

variable {n H : ℕ} (X : RankData n H) {h i j t : ℕ}

theorem touch (hi : i ∈ X.occupied h) (hi' : i+1 ∈ X.occupied h) :
    (X.block h i).hi+1 = (X.block h (i+1)).lo := by
  have ha := X.block_lt hi hi' (Nat.lt_succ_self _)
  let x : Fin (n+1) := ⟨(X.block h i).hi+1, Nat.lt_succ_of_le
    (Nat.succ_le_iff.mpr (ha.trans_le ((X.block h (i+1)).nonempty.trans (X.block_hi _ _))))⟩
  have hx := X.index_mem h x
  obtain ⟨hl,hu⟩ := (X.mem_block hx x).mpr rfl
  change _ ≤ (X.block h i).hi+1 at hl
  change (X.block h i).hi+1 ≤ _ at hu
  have hs : i < X.index h x := by
    rcases lt_trichotomy i (X.index h x) with hlt|he|hgt
    · exact hlt
    · rw [← he] at hu
      omega
    · have h₁ := X.block_lt hx hi hgt
      have h₂ := (X.block h i).nonempty
      omega
  rcases Nat.eq_or_lt_of_le hs with he|hg
  · rw [← he] at hl
    exact le_antisymm ha hl
  · have h₁ := X.block_lt hi' hx hg
    have h₂ := (X.block h (i+1)).nonempty
    omega

theorem extreme (hi : i ∈ X.occupied h) (hi' : i+1 ∈ X.occupied h)
    (si : i/2^t ≠ (i+1)/2^t) :
    (X.block (h+t) (i/2^t)).hi = (X.block h i).hi ∧
    (X.block (h+t) ((i+1)/2^t)).lo = (X.block h (i+1)).lo := by
  have h₁ := (X.block_nested (k := t) hi rfl).2
  have h₂ := (X.block_nested (k := t) hi' rfl).1
  have h₃ := X.block_lt (X.ancestor_mem hi t) (X.ancestor_mem hi' t)
    (lt_of_le_of_ne (Nat.div_le_div_right (Nat.le_succ i)) si)
  have h₄ := X.touch hi hi'
  omega

theorem arm_unique (hi : i ∈ X.occupied h) (hi' : i+1 ∈ X.occupied h)
    (hj : j ∈ X.occupied h) (hj' : j+1 ∈ X.occupied h)
    (si : i/2^t ≠ (i+1)/2^t) (sj : j/2^t ≠ (j+1)/2^t)
    (right : Bool) (he : (if right then (i+1)/2^t else i/2^t) =
      (if right then (j+1)/2^t else j/2^t)) : i = j := by
  have ha := X.extreme hi hi' si
  have hb := X.extreme hj hj' sj
  have hc := X.touch hi hi'
  have hd := X.touch hj hj'
  have eq : (X.block h i).hi = (X.block h j).hi := by
    cases right
    · change i/2^t = j/2^t at he
      rw [he] at ha
      omega
    · change (i+1)/2^t = (j+1)/2^t at he
      rw [he] at ha
      omega
  by_contra hn
  have hi₀ := (X.block h i).nonempty
  have hj₀ := (X.block h j).nonempty
  rcases X.block_disjoint hi hj hn with h|h <;> omega

end
end IntervalSums.RankData
