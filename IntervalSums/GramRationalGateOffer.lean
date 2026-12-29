/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramRationalFrame
public import IntervalSums.GramLayerSize
public import IntervalSums.GramSiteBits

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Conditional coverage through a tuple occurrence and header gate
-/
namespace IntervalSums.Signed.Gram
open Finset Flow.TreeGram Flow.TreeGram.Automaton Upper Upper.NamedKey Upper.NamedKey.GridFit

variable {T Ω J : Type} [DecidableEq T] (x : Ω → Flow.Tree T)
    (v : T) (A : Test T) (L : J → Test T)

def gated (p : J) : Test T := (test (occurrences v)).both (A.both (L p))

theorem gated_bits (h : Bits A.read) (p : J) (hp : Bits (L p).read) :
    Bits (gated v A L p).read :=
  Bits.tensor (Bits.additive fun _ => Bit.indicator _) (Bits.tensor h hp)

theorem gated_states {m : ℕ} (h : A.states ≤ 2 ^ (ExpandedPositions.width 16 m * Full.cap m * 5))
    (p : J) (hp : (L p).states ≤ 2 ^ (16*layerBits m)) :
    (gated v A L p).states ≤ 2 ^ (packetConstant * 2^m) := by
  rw [gated,Test.states_both,Test.states_both]
  have hc : (test (occurrences v)).states ≤ 2 ^ 1 := by simp [Test.states,test]
  apply (Nat.mul_le_mul hc (Nat.mul_le_mul h hp)).trans
  rw [← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  exact le_trans (by omega) (packet_bound m)

theorem gated_offer (f y : Ω → ℝ) (g : Ω → Prop) [DecidablePred g]
    (hv : ∀ ω, (x ω).count v = 0 ∨ (x ω).count v = 1)
    (ha : ∀ ω, 0 < (x ω).count v → (A.eval (x ω) : ℝ) = if g ω then 1 else 0)
    (hp : Offered x (fun ω => 0 < (x ω).count v ∧ g ω) L y)
    (he : ∀ ω, f ω = if 0 < (x ω).count v ∧ g ω then y ω else 0) :
    Offered x (fun _ => True) (gated v A L) f := by
  obtain ⟨p,c,hc,h⟩ := hp
  refine ⟨p,c,hc,fun ω _ => ?_⟩
  have hh : ((test (occurrences v)).eval (x ω) : ℝ) = (x ω).count v :=
    occurrences_value _ _
  rw [gated,Test.eval_both,Test.eval_both,Rat.cast_mul,Rat.cast_mul,hh,he]
  rcases hv ω with hz|hz
  · simp [hz]
  have hv : 0 < (x ω).count v := by rw [hz]; exact zero_lt_one
  rw [ha ω hv,hz]
  by_cases hg : g ω
  · simp [hg,h ω ⟨hv,hg⟩]
  simp [hg]

end IntervalSums.Signed.Gram
