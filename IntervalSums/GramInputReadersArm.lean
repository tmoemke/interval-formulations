/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramInputReadersArmBase
public import IntervalSums.GramSiteBits

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Bit weights for the upward-arm tests
-/
namespace IntervalSums.Signed.Gram.Rising
open Flow.TreeGram Flow.TreeGram.Automaton Upper Upper.NamedKey Upper.NamedKey.ExpandedPositions RankData

set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
set_option quotPrecheck false

theorem sum_bits {T Q R : Type} {A : Automaton T Q} {B : Automaton T R}
    (a : Bits A) (b : Bits B) : Bits (A.plus B) := by
  constructor
  · intro t i
    cases i <;> first | exact a.leaf _ _ | exact b.leaf _ _
  · intro t i j
    cases i <;> cases j <;> first | exact Bit.zero | exact a.unary _ _ _ | exact b.unary _ _ _
  · intro t i j k
    cases i <;> cases j <;> cases k <;>
      first | exact Bit.zero | exact a.split _ _ _ _ | exact b.split _ _ _ _
  intro i
  cases i <;> first | exact a.final _ | exact b.final _

variable {n H D k m : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} (C : Cuts) (u : ℕ) (b : Fin 16)
    (d : Fin (Full.cap m)) (t : Fin (1+d.val))
    (missing : Bool) (p : ShortHeader.Tag m → ℕ → ℕ → Bool) (q : ℕ → ℕ → Bool)

local notation "run" => read (P := P) (X := X) (δ := δ) (H := H) (D := D) (k := k)

theorem read_bits : Bits (run C u b d t missing p q).read := by
  unfold read
  by_cases hv : valid C b d t n H u
  · rw [if_pos hv]
    dsimp only [query,test]
    apply sum_bits
    · apply Bits.tensor
      · exact Bits.blockAt _ _ _ (fun _ _ _ => Bit.indicator _)
      apply Bits.tensor <;> exact Bits.blockAt _ _ _ (fun _ _ _ => Bit.indicator _)
    refine Bits.scale ?_ (Bit.indicator _)
    apply sum_bits
    · exact Bits.blockAt _ _ _ (fun _ _ _ => Bit.indicator _)
    apply Bits.tensor
    · exact Bits.blockAt _ _ _ (fun _ _ _ => Bit.indicator _)
    apply sum_bits
    · exact Bits.blockAt _ _ _ (fun _ _ _ => Bit.indicator _)
    apply Bits.tensor <;> exact Bits.blockAt _ _ _ (fun _ _ _ => Bit.indicator _)
  rw [if_neg hv]
  exact Bits.constant (Bit.indicator _)

end IntervalSums.Signed.Gram.Rising
