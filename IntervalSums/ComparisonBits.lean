/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Binary prefixes and comparison

The prefix of length zero is empty. The bit numbered `e` is the
first bit after the prefix of length `e`. All integers use leading
zeroes to the same width.
-/

namespace IntervalSums.Comparison
open Finset

abbrev Number (d : ℕ) := Fin (2^d)

variable {d : ℕ}

def headBits (y : Number d) (e : ℕ) := y.val / 2^(d-e)

def bit (y : Number d) (e : ℕ) : Bool := decide (headBits y (e+1) % 2 = 1)

@[simp] theorem head_zero (y : Number d) : headBits y 0 = 0 := by
  simp [headBits, Nat.div_eq_of_lt y.isLt]

@[simp] theorem head_full (y : Number d) : headBits y d = y.val := by simp [headBits]

theorem head_step (y : Number d) {e : ℕ} (he : e < d) :
    headBits y e = headBits y (e+1) / 2 := by
  unfold headBits
  rw [Nat.div_div_eq_div_mul, ← pow_succ, show d-(e+1)+1 = d-e by omega]

theorem head_eq (y a : Number d) {e : ℕ} (he : e ≤ d) :
    headBits y e = headBits a e ↔ ∀ i < e, bit y i = bit a i := by
  induction e with
  | zero => simp
  | succ e ih =>
    have hp : e < d := he
    have hs : headBits y (e+1) = headBits a (e+1) ↔
        headBits y e = headBits a e ∧ bit y e = bit a e := by
      rw [head_step y hp,head_step a hp]
      unfold bit
      simp only [decide_eq_decide]
      omega
    rw [hs,ih hp.le]
    exact ⟨fun h i hi => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)).elim
      (h.1 i) (fun h' => h'.symm ▸ h.2),
      fun h => ⟨fun i hi => h i (by omega),h e (by omega)⟩⟩

def lengths (y a : Number d) :=
  (range (d+1)).filter (fun e => headBits y e = headBits a e)

theorem lengths_nonempty (y a : Number d) : (lengths y a).Nonempty :=
  ⟨0,by simp [lengths]⟩

def lcp (y a : Number d) := (lengths y a).max' (lengths_nonempty y a)

theorem lcp_spec (y a : Number d) :
    lcp y a ≤ d ∧ headBits y (lcp y a) = headBits a (lcp y a) := by
  have he := max'_mem _ (lengths_nonempty y a)
  exact ⟨Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp he).1),(mem_filter.mp he).2⟩

theorem prefix_iff (y a : Number d) (e : ℕ) :
    e ≤ lcp y a ↔ e ≤ d ∧ headBits y e = headBits a e := by
  obtain ⟨hl,hh⟩ := lcp_spec y a
  constructor
  · intro h
    exact ⟨h.trans hl, (head_eq y a (h.trans hl)).mpr
      (fun i hi => (head_eq y a hl).mp hh i (hi.trans_le h))⟩
  rintro ⟨he,h⟩
  exact le_max' _ _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le he), h⟩)

/-- One final bit determines strict order. -/
def finish (d e : ℕ) (v : Bool) : Bool := decide (e < d) && !v

theorem finish_correct (y a : Number d) :
    finish d (lcp y a) (bit y (lcp y a)) = decide (y < a) := by
  let e := lcp y a
  obtain ⟨hl,hh⟩ := lcp_spec y a
  rcases hl.eq_or_lt with he|he
  · rw [he] at hh ⊢
    have eq : y = a := Fin.ext (by simpa using hh)
    simp [eq,finish]
  have hne : headBits y (e+1) ≠ headBits a (e+1) :=
    fun h => Nat.not_succ_le_self e ((prefix_iff y a _).mpr ⟨he,h⟩)
  rw [head_step y he,head_step a he] at hh
  have hlt : y < a ↔ headBits y (e+1) < headBits a (e+1) := by
    constructor
    · intro h
      exact lt_of_le_of_ne (Nat.div_le_div_right h.le) hne
    intro h
    exact lt_of_not_ge (fun h' => h.not_ge (Nat.div_le_div_right h'))
  apply Bool.eq_iff_iff.mpr
  simp [finish,he,bit,hlt]
  unfold e at *
  omega

end IntervalSums.Comparison
