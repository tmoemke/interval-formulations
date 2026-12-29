/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramTurns

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reading a complete rank with two states

One remembered bit suffices. At each occupied height the contribution
is the corresponding binary digit times its place value.
-/
namespace IntervalSums.Flow.TreeGram.Automaton
open Finset Decorated

variable {n H D k : ℕ} {S A I Z B T : Type}
    {P : Instance n A S I Z} {X : Fin n → A → ℕ} {δ : ℝ} {W : Rules B}

theorem subtotal_sum {J : Type} (s : Finset J) (f : J → T → ℚ) (x : Tree T) :
    subtotal (fun t => ∑ i ∈ s, f i t) x = ∑ i ∈ s, subtotal (f i) x := by
  induction x <;> simp [subtotal,sum_add_distrib, *]

private theorem binary (r d : ℕ) :
    (∑ h ∈ range d, 2^h * (r / 2^h % 2)) = r % 2^d := by
  induction d with
  | zero => simp [Nat.mod_one]
  | succ d ih =>
    rw [sum_range_succ,ih,pow_succ]
    exact Nat.mod_mul.symm

def bitWeight (h : ℕ) (u : Fin (2^1)) : ℚ := 2^h * u.val

variable (turn : B → Fin (2^k)) (t : Fin (n+1))

def lowerBits (d : ℕ) : Automaton (Decor P X δ H D W) Bool :=
  additive (fun v => ∑ h ∈ range d, priceAt turn t h (bitWeight h) v)

theorem lowerBits_value (hw : TurnRead.Carries W turn) (hk : 0 < k) {d : ℕ} (hd : d ≤ H+1)
    {x : Tree (Decor P X δ H D W)} (hx : (grammar P X δ H D W).Accepted x) :
    (lowerBits turn t d).value x = ((TurnRead.rank x t % 2^d : ℕ) : ℚ) := by
  rw [lowerBits,additive_value,subtotal_sum,← binary,Nat.cast_sum]

  refine sum_congr rfl fun h hh => ?_
  have he := readAt_value turn t h (bitWeight h) hw hk ((mem_range.mp hh).le.trans hd) hx
  rw [readAt,additive_value] at he
  rw [he,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rfl

def readRank : Automaton (Decor P X δ H D W) Bool := lowerBits turn t (H+1)

theorem readRank_value (hw : TurnRead.Carries W turn) (hk : 0 < k)
    {x : Tree (Decor P X δ H D W)} (hx : (grammar P X δ H D W).Accepted x) :
    (readRank turn t).value x = (TurnRead.rank x t : ℚ) := by
  rw [readRank,lowerBits_value turn t hw hk le_rfl hx,Nat.mod_eq_of_lt]
  have h := (decode hx).choose_spec.2.1.1.valid 0
  simpa only [Nat.zero_add] using! (h.bounds.2 t.val (Nat.zero_le _) t.isLt).2

end IntervalSums.Flow.TreeGram.Automaton
