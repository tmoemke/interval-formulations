/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramPairTag
public import IntervalSums.GramOutputSize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# State bound for the enlarged tag test
-/
namespace IntervalSums.Signed.Gram.Literal
open Flow.TreeGram.Automaton TurnRead.Physical.Direct

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {n H D k m : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} (t : Fin (n+1)) (h : ℕ)
    (u : Bool → Fin (n+1)) (T : ℕ → ℚ) (M : ℕ) (τ : PairTag n H m)

local notation "Tuple" => Decor P X δ H D (TurnRead.rules k)


def optionsLimit (n H m : ℕ) := 1 + ((H+1)*3*Full.cap m*(n+1)^4)*8

def pairLimit (n H m : ℕ) :=
  readerLimit n m * (optionsLimit n H m ^ 4 * 2^9)

theorem options_states :
    (optionsTest t h τ : Test Tuple).states ≤ optionsLimit n H m ^ 4 := by
  have hc (b c : Bool) :
      (candidate t h b c (τ.2.1 b c) : Test Tuple).states ≤ optionsLimit n H m := by
    unfold optionsLimit
    rw [← Incidence.site_card]
    exact candidate_states ..
  simp only [optionsTest,pair,Test.states_both]
  rw [show 4 = 2+2 from rfl,pow_add,pow_two]
  exact Nat.mul_le_mul (Nat.mul_le_mul (hc false false) (hc false true))
    (Nat.mul_le_mul (hc true false) (hc true true))

theorem buckets_states : (bucketsTest t h τ : Test Tuple).states ≤ 2^9 := by
  have he : Fintype.card (Bool → Option Bool) = 9 := by simp
  rw [← he]
  exact Test.states_all _ fun _ => Fintype.card_bool.le

theorem pairReader_states [Fintype I] (E : Upper.NamedKey.ExpandedPositions.Heights n I H)
    (ht : ∀ i, (T i : ℝ) = E.T h i) (hn : 0 < n) :
    (pairReader t h u T M τ : Test Tuple).states ≤ pairLimit n H m := by
  rw [pairReader,Test.states_both,Test.states_both]
  exact Nat.mul_le_mul (reader_states t h u T M τ.1 E ht hn)
    (Nat.mul_le_mul (options_states ..) (buckets_states ..))

end IntervalSums.Signed.Gram.Literal

