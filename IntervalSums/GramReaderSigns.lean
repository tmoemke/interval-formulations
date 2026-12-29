/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramSigns
public import IntervalSums.GramSiteBits
public import IntervalSums.GramOutput

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Signed unit weights for a complete tag indicator
-/
namespace IntervalSums.Signed.Gram
open Flow.TreeGram Flow.TreeGram.Automaton TurnRead.Physical.Direct

variable {J : Type} {a c : Test J}

abbrev Signs (a : Test J) := Weights a.read 1 1

theorem Signs.ofBits (ha : Bits a.read) : Signs a := ha.weights (by decide) le_rfl

theorem Signs.both (ha : Signs a) (hc : Signs c) : Signs (a.both c) :=
  Weights.sign_tensor ha hc

theorem Signs.times {r : ℚ} (ha : Signs a) (hr : Bit r) : Signs (a.times r) :=
  Weights.sign_scale ha (by decide) le_rfl (hr.bound (by decide) le_rfl)

theorem Signs.minus (ha : Signs a) : Signs a.minus :=
  Weights.join_add ((Bits.constant Bit.one).weights (by decide) le_rfl)
    (Weights.sign_scale ha (by decide) le_rfl Bound.minusOne)

namespace Literal

theorem choice_signs (ha : Signs a) (hc : Signs c) (o : Option Bool) :
    Signs (choose a c o) := by
  rcases o with _|(_|_)
  · exact ha.minus.both hc.minus
  · exact ha
  exact ha.minus.both hc

theorem pair_signs {f : Bool → Test J} (hf : ∀ i, Signs (f i)) : Signs (pair f) :=
  (hf false).both (hf true)

variable {n H D k m : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} (t : Fin (n+1)) (h : ℕ)
    (u : Bool → Fin (n+1)) (T : ℕ → ℚ) (M : ℕ) (τ : Tag n m)

local notation "Tuple" => Decor P X δ H D (TurnRead.rules k)

theorem raw_signs (d : Fin (Full.cap m)) (s v : Span n) (w : ℕ) :
    Signs (rawTest t h T M d s v w : Test Tuple) := by
  unfold Signs rawTest test Raw.machine
  dsimp only
  apply Weights.join_add
  · exact (Bits.constant (Bit.indicator _)).weights (by decide) le_rfl
  apply Weights.join_all
  intro i
  apply Weights.sign_scale _ (by decide) le_rfl (Bound.bit_sub (Bit.indicator _) (Bit.indicator _))
  apply Bits.weights _ (by decide) le_rfl
  apply Bits.sumOf
  intro r
  apply Bits.markBatch
  intro j hj l
  exact Bit.indicator _

theorem span_signs (s : Span n) : Signs (spanTest t h s : Test Tuple) :=
  Signs.ofBits (Bits.blockAt id t h (fun _ _ _ => Bit.indicator _))

theorem choiceTest_signs (b : Bool) :
    Signs (choiceTest t h (u b) T M (τ.2.2.2.2.1 b) τ.2.2.2.2.2 τ.2.1 b (τ.1 b) : Test Tuple) := by
  apply choice_signs
  · apply Signs.times _ (Bit.indicator _)
    apply Signs.ofBits
    apply Bits.blockAt
    exact fun _ _ _ => Bit.indicator _
  dsimp only [otherTest,neighborTest]
  apply Signs.times _ (Bit.indicator _)
  apply Signs.both
  · apply Weights.readAt (by decide) le_rfl
    exact fun _ => (Bit.indicator _).bound (by decide) le_rfl
  apply Signs.both
  · apply Weights.readAt (by decide) le_rfl
    exact fun _ => (Bit.indicator _).bound (by decide) le_rfl
  apply Signs.ofBits
  apply Bits.blockAt
  exact fun _ _ _ => Bit.indicator _

theorem reader_signs : Signs (reader t h u T M τ : Test Tuple) := by
  unfold reader
  apply Signs.both (span_signs ..)
  apply Signs.both
  · apply pair_signs
    intro b
    exact span_signs ..
  apply Signs.both
  · apply Weights.readAt (by decide) le_rfl
    exact fun _ => (Bit.indicator _).bound (by decide) le_rfl
  apply Signs.both
  · apply pair_signs
    exact choiceTest_signs t h u T M τ
  apply Signs.both
  · apply Weights.readAt (by decide) le_rfl
    exact fun _ => (Bit.indicator _).bound (by decide) le_rfl
  apply pair_signs
  intro b
  exact raw_signs ..

end Literal
end IntervalSums.Signed.Gram

