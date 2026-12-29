/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.RationalStorage

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Dynamic programming with polynomial bit costs

Here the input length parameter includes the bit bound b on input
rationals. The score routine is allowed polynomial output length on
the rational arguments that can occur. We charge a fixed polynomial
in the operand and index lengths for each elementary operation.
-/
namespace IntervalSums.Enumerate.Data
open Protocol Optimization Compact

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
set_option exponentiation.threshold 16384

variable {n : ℕ} {S A I Z : Type} [Fintype I] [Nonempty I] [Fintype Z]
    {P : Instance n A S I Z} (d : Data P) (ε : ℚ) (q : Input I)
    (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1) (s : Input S) (a : Input A)
    (w : Z → ℚ) (c : Fin n → A → ℚ)
    [DecidableEq S] [DecidablePred P.initial] [DecidablePred P.final]
    [∀ i s a v, Decidable (P.transition i s a v)]


local notation "N₁" => length n s.data.length a.data.length q.data.length (Fintype.card Z)
local notation "wc" => (fun z => (w z : ℝ))
local notation "cc" => (fun i a => (c i a : ℝ))

local notation "out" => d.measured ε q hn he he' s a w c


variable (b r degree : ℕ)

local notation "B₁" => operand (N₁+b) n b q.data.length (Fintype.card Z) ((N₁+b)^r)
  (depth ε) (Scale.Rational.Table.height (d.table ε q))

theorem bit_time (h : d.Size ε b) (hor : d.Oracle b ((N₁+b)^r) q.data.length)
    (hw : ∀ z, Bits b (w z)) (hc : ∀ i a, Bits b (c i a)) :
    ((out).1.elim (¬ ∃ x, P.Accepted x) (fun letters => ∃ x, letters = List.ofFn x ∧
      P.Accepted x ∧ ∀ y, P.Accepted y → P.payoff cc wc y - ε * mass wc ≤ P.payoff cc wc x)) ∧
    Storage (d:=d) (ε:=ε) q hn he he' s a w c B₁ ∧
    scoreBits b q.data.length ≤ (N₁+b)^500 ∧
    B₁ ≤ (N₁+b)^(2*r+2048) ∧
    (charge (out).2 B₁ degree : ℝ) ≤
      (2:ℝ)^((165388*2^20*(exponentBound r degree:ℝ))/(ε:ℝ)) *
      (↑(N₁+b):ℝ)^exponentBound r degree := by
  let N := N₁ + b
  have hN : 1024 ≤ N := by unfold N length; omega
  have hn' : n ≤ N := by unfold N length; omega
  have hb : b ≤ N := by unfold N length; omega
  have hi : q.data.length ≤ N := by unfold N length; omega
  have hz : Fintype.card Z ≤ N := by unfold N length; omega
  have hk : Within N (N^r) r := le_rfl
  have hop : Within N B₁ (2*r+2048) :=
    operand_le hN hn' hb hi hz hk (h.table_le q) h.depth_le
  refine ⟨(d.arithmetic_time ε q hn he he' s a w c).1,?_,score_within hN hb hi,hop,?_⟩
  · exact h.fits q hn he he' s a w c hor hw hc operand_bounds.2.2.2.2.2.1
  · have hs := d.operations ε q hn he he' s a w c (N:=N) (Nat.le_add_right _ _)
    have hR : N ≤ budget N ε := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    have hp : 0 < (ε:ℝ) := by exact_mod_cast he
    have hp' : (ε:ℝ) ≤ 1 := by exact_mod_cast he'
    exact Within.real hp hp' (charge_le (by omega) hs (within_lift hR hop) degree)

end IntervalSums.Enumerate.Data

