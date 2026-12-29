/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramSliceMark

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reading many descendants in a common meeting

A mark in the b-th relative block of depth u is a mark of the ancestor
at resolution u+d. This identity concerns exact rank searches, including
coincident thresholds. At a vacant block the boundary searches agree.
-/
namespace IntervalSums.Flow.TreeGram.Automaton
open Finset Decorated Comparison.Pivot.Band Comparison.Pivot.Band.MarkRoute

variable {n H D k : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ}

local notation "T" => Decor P X δ H D (TurnRead.rules k)
local notation "G" => grammar P X δ H D (TurnRead.rules k)
local notation "U" => Decorated.State n H D S (Fin (2^k))

open Marks

theorem child_threshold (h u d b i : ℕ) :
    threshold (h+u) (u+d) (b*2^d+i) = IntervalSums.Route.threshold h d b i := by
  let c := ceilDiv (i * 2^h) (2^d)
  have hc : i * 2^h ≤ 2^d * c := (ceilDiv_le_iff (Nat.two_pow_pos _)).mp le_rfl
  have he (v : ℕ) :
      threshold (h+u) (u+d) (b*2^d+i) ≤ v ↔
        2^d*(b*2^h) + i*2^h ≤ 2^d*v := by
    rw [threshold,ceilDiv_le_iff (Nat.two_pow_pos _),pow_add,pow_add,
      ← Nat.mul_le_mul_left_iff (Nat.two_pow_pos u) (n := 2^d*(b*2^h)+i*2^h)]
    ring_nf
  apply le_antisymm
  · rw [he,IntervalSums.Route.threshold,mul_add]
    exact Nat.add_le_add_left hc _
  · have hl := (he _).mp le_rfl
    have hu := (Nat.mul_le_mul_left_iff (Nat.two_pow_pos d)).mp
      ((Nat.le_add_right ..).trans hl)
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hu
    rw [hr,mul_add] at hl
    rw [hr,IntervalSums.Route.threshold]
    exact Nat.add_le_add_left ((ceilDiv_le_iff (Nat.two_pow_pos _)).mpr
      (Nat.le_of_add_le_add_left hl)) _

theorem child_index {u d b i : ℕ} (hb : b < 2^u) (hi : i ≤ 2^d) :
    b*2^d+i ≤ 2^(u+d) := by
  rw [pow_add]
  exact (Nat.add_le_add_left hi _).trans (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hb)

theorem parent_mark (R : RankData n H) {h u j a : ℕ} (ha : a / 2^u = j) (d i : ℕ) :
    (R.block (h+u) j).mark (2^(u+d)) (a%2^u*2^d+i) =
      IntervalSums.Route.position R h u j a (2^d) i := by
  rw [Block.mark,IntervalSums.Route.position,IntervalSums.Route.absolute R ha]
  rw [Block.threshold,R.block_width,← threshold,child_threshold]

variable {x : Tree (Decor P X δ H D (TurnRead.rules k))} {R : RankData n H}
    (hx : (grammar P X δ H D (TurnRead.rules k)).Accepted x)
    (hr : ∀ i, TurnRead.rank x i = R.r i)
    (t : Fin (n+1)) (h : ℕ) {J : Type} (s : Finset J)
    (u b d i : J → ℕ) (f : J → ℕ → ℚ)

def descendantBatch : Automaton T SliceState :=
  markBatch t h s (fun j => u j + d j) (fun j => b j * 2^(d j) + i j) f

include hx hr in
theorem descendantBatch_value (a : J → ℕ) (hh : h ≤ H+1)
    (hu : ∀ j ∈ s, u j ≤ h)
    (hd : ∀ j ∈ s, u j + d j ≤ k) (hi : ∀ j ∈ s, i j ≤ 2^(d j))
    (ha : ∀ j ∈ s, a j / 2^(u j) = R.index h t)
    (hb : ∀ j ∈ s, a j % 2^(u j) = b j) :
    (descendantBatch t h s u b d i f).value x =
      ∏ j ∈ s, f j (IntervalSums.Route.position R (h-u j) (u j) (R.index h t)
        (a j) (2^(d j)) (i j)) := by
  unfold descendantBatch
  rw [markBatch_value t h hx hr _ _ _ _ hh hd
    (fun j hj => child_index ((hb j hj) ▸ Nat.mod_lt _ (Nat.two_pow_pos _)) (hi j hj))]
  refine prod_congr rfl fun j hj => ?_
  rw [← hb j hj,← parent_mark R (ha j hj),Nat.sub_add_cancel (hu j hj)]

include hx hr in
theorem descendantBatch_occupied (a : J → ℕ) (hh : h ≤ H+1)
    (hu : ∀ j ∈ s, u j ≤ h)
    (hd : ∀ j ∈ s, u j + d j ≤ k) (hi : ∀ j ∈ s, i j ≤ 2^(d j))
    (ha : ∀ j ∈ s, a j / 2^(u j) = R.index h t)
    (hb : ∀ j ∈ s, a j % 2^(u j) = b j)
    (ho : ∀ j ∈ s, a j ∈ R.occupied (h-u j)) :
    (descendantBatch t h s u b d i f).value x =
      ∏ j ∈ s, f j ((R.block (h-u j) (a j)).mark (2^(d j)) (i j)) := by
  rw [descendantBatch_value hx hr t h s u b d i f a hh hu hd hi ha hb]
  exact prod_congr rfl fun j hj => congrArg (f j)
    (IntervalSums.Route.position_eq R (ho j hj) (ha j hj) (Nat.two_pow_pos _) (hi j hj))

end IntervalSums.Flow.TreeGram.Automaton
