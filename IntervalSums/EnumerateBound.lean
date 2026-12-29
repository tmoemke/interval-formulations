/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.EnumerateWork

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Rational finite solver for the compact transition system

This counts visits in the list algorithm, including the linear table
searches. Bit complexity of the primitives is separate.
-/
namespace IntervalSums.Enumerate
open Protocol Ordinary Optimization Compact

set_option synthInstance.maxSize 4096
set_option maxRecDepth 3000
set_option exponentiation.threshold 8192

variable {n : ℕ} {S A I Z : Type} [DecidableEq S] [Fintype I] [Fintype Z]
    (P : Instance n A S I Z) {ε : ℝ} (U : Scale.Reduction n (Scale.scales P) (ε/2))
    (w : Z → ℝ) (c : Fin n → A → ℝ)
    (hD : 0 < Scale.digits (ε/2)) (s : Input S) (a : Input A)
    (judge : Test P (integerTable P U) (ε/2/8) U.H (Scale.digits (ε/2)) (Compact.labelRules P U w))
    (roots : Roots P (integerTable P U) (ε/2/8) U.H (Scale.digits (ε/2)) (Compact.labelRules P U w))
    (f : Compact.Tuple P U w → ℚ)

local notation "N₀" => sizeParameter n s.data.length a.data.length (Fintype.card I) 0
local notation "out" => execute hD s a judge roots f

theorem compact_work (he : 0 < ε) (he' : ε ≤ 1) :
    ((out).2 : ℝ) ≤
      (2:ℝ)^((2*sizeConstant:ℝ)/ε) * (N₀:ℝ)^8192 := by
  let R := budget N₀ ε
  have hn : N₀ ≤ R := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have p := parameters (N := N₀) he he' (Scale.short P U) (by unfold sizeParameter; omega)
  have hs : s.data.length ≤ R := (by unfold sizeParameter; omega : s.data.length ≤ N₀).trans hn
  have ha : a.data.length ≤ R := (by unfold sizeParameter; omega : a.data.length ≤ N₀).trans hn
  have hx := execute_bound hD s a judge roots f p hs ha
  have hb := Size.real_bound (N := N₀) he he' (le_refl (R^4096))
  apply ((Nat.cast_le (α := ℝ)).mpr hx).trans
  rw [Nat.cast_pow _ 2]
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hb 2).trans_eq
  rw [mul_pow,← pow_mul,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    show (sizeConstant:ℝ)/ε * (↑(2:ℕ):ℝ) = 2*sizeConstant/ε by push_cast; ring]

theorem execute_correct (hn : 0 < n) (he : 0 < ε) (he' : ε ≤ 1)
    (hf : ∀ t : Compact.Tuple P U w, ((f t : ℚ) : ℝ) = Decorated.output c t) :
    (out).1.elim (¬ ∃ x, P.Accepted x) (fun letters => ∃ x, letters = List.ofFn x ∧
      P.Accepted x ∧ ∀ y, P.Accepted y → P.payoff c w y - ε * mass w ≤ P.payoff c w x) := by
  have h := word_correct P U w c hD s a judge roots f hn he he' hf
  rw [execute_eq]
  cases hx : word hD s a judge roots f with
  | none => rw [hx] at h; exact h
  | some x => rw [hx] at h; exact ⟨x,rfl,h⟩

end IntervalSums.Enumerate
