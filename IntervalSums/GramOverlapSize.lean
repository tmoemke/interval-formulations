/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramOverlap

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# State and weight bounds for the overlap rows
-/
namespace IntervalSums.Signed.Gram.Incidence
open Upper TurnRead.Physical.Direct Flow.TreeGram Flow.TreeGram.Automaton

variable {n H D k m : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} (level : I → ℕ) (anchor : I × Bool → ℕ)
    (c : Site n H m ⊕ I × Bool)

local notation "Tuple" => Decor P X δ H D (TurnRead.rules k)

theorem overlap_states : (overlap level anchor c : Test Tuple).states ≤
    60 * U₀ n + 8 * ((H+1)*3*Full.cap m*(n+1)^4) := by
  cases c with
  | inl G =>
    change Fintype.card (Bool × Bool × Bool) ≤ _
    simp only [Fintype.card_prod,Fintype.card_bool,U₀]
    omega
  | inr j =>
    change Fintype.card ((Σ _ : Fin (60*(Nat.clog 2 (n+2)+10)), Unit) ⊕
      (Σ _ : Site n H m, Bool × Bool × Bool)) ≤ _
    simp [Fintype.card_sigma,site_card,U₀,mul_comm]

theorem overlap_signs : Signs (overlap level anchor c : Test Tuple) := by
  cases c with
  | inl G => exact Signs.ofBits (reader_bits G id)
  | inr j =>
    unfold Signs overlap test
    dsimp only
    apply Weights.join_add
    · apply Weights.join_all
      exact fun _ => (Bits.constant Bit.one).weights (by decide) le_rfl
    apply Weights.join_all
    intro G
    apply Weights.sign_scale ((reader_bits G id).weights (by decide) le_rfl) (by decide) le_rfl
    rw [← zero_sub]
    exact Bound.bit_sub Bit.zero (Bit.indicator _)

end IntervalSums.Signed.Gram.Incidence

