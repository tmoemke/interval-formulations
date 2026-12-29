/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PairInputs

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Copied and fresh slots of a paired list

Each child can supply the smaller of the two lengths. At the final
depth the outgoing length is zero, so the entire list is fresh.
-/
namespace IntervalSums.Upper.NamedKey.GridFit.Lengths
open Classical
noncomputable section

def copies (q t l : ℕ) := min (slots q t l) (slots q (t+1) l)

abbrev Chosen (q t l : ℕ) := Fin (copies q t l)
abbrev Fresh (q t l : ℕ) := Fin (slots q t l - copies q t l)

def order (q t l : ℕ) : (Chosen q t l ⊕ Fresh q t l) ≃ Fin (slots q t l) :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (min_le_left _ _)))

def into (q t l : ℕ) (j : Bool) : Chosen q t l ↪ Child q t l j :=
  Fin.castLEEmb (min_le_right _ _)

theorem enough (q t l : ℕ) : ∀ j, Nonempty (Chosen q t l ↪ Child q t l j) :=
  fun j => ⟨into q t l j⟩

theorem positive {t d : ℕ} (ht : t ≤ d) (l : ℕ) : 0 < slots (2^d) t l := by
  have hp := Nat.div_pos (Nat.pow_le_pow_right (by decide : 0 < 2) ht) (Nat.two_pow_pos t)
  unfold slots
  positivity

theorem copied {t d : ℕ} (ht : t < d) (l : ℕ) : 0 < copies (2^d) t l :=
  lt_min (positive ht.le l) (positive ht l)

theorem last (d l : ℕ) : slots (2^d) (d+1) l = 0 := by
  have h : 2^d < (2:ℕ)^(d+1) :=
    Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _)
  simp [slots,Nat.div_eq_of_lt h]

theorem all_fresh (d l : ℕ) : copies (2^d) d l = 0 := by simp [copies,last]

end
end IntervalSums.Upper.NamedKey.GridFit.Lengths
