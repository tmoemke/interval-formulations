/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramReadySingle
public import IntervalSums.GramInputReadersArm

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# State and coefficient bounds at the grid and descending positions
-/
namespace IntervalSums.Flow.TreeGram

theorem Machine.bits {T Q : Type} [DecidableEq Q] (D : Machine T Q) : Bits D.table :=
  ⟨fun _ _ => Bit.indicator _,fun _ _ _ => Bit.indicator _,
   fun _ _ _ _ => Bit.indicator _,fun _ => Bit.indicator _⟩

end IntervalSums.Flow.TreeGram

namespace IntervalSums.Signed.Gram.PairRead
open Flow.TreeGram Flow.TreeGram.Automaton Upper Upper.NamedKey RankData

set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {n H D k m : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} (C : Cuts) (u : ℕ) (b : Fin 16)
    (d : Fin (Full.cap m)) (t : Fin (m+1))
    (missing : Bool) (p : ShortHeader.Tag m → ℕ → ℕ → Bool) (q : ℕ → ℕ → Bool)

local notation "Tuple" => Decor P X δ H D (TurnRead.rules k)

theorem testAt_bits (a : Fin (n+1)) (h : ℕ) (side : Option Bool)
    (missing : Bool) (p q : ℕ → ℕ → Bool) :
    Bits (testAt a h side missing p q : Test Tuple).read := by
  unfold testAt
  by_cases hh : h ≤ H+1
  · rw [if_pos hh]
    cases side
    · apply Bits.blockAt
      exact fun _ _ _ => Bit.indicator _
    apply Rising.sum_bits
    · apply Bits.tensor
      · apply Bits.blockAt
        exact fun _ _ _ => Bit.indicator _
      exact Machine.bits _
    exact Machine.bits _
  rw [if_neg hh]
  exact Bits.constant (Bit.indicator _)

end IntervalSums.Signed.Gram.PairRead

namespace IntervalSums.TurnRead.Physical.Build.Closed.Position
open Flow.TreeGram Flow.TreeGram.Automaton Signed.Gram Upper Upper.NamedKey RankData

set_option maxRecDepth 4096
set_option synthInstance.maxSize 8192

variable {n H D k m : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} (C : Cuts) (u : ℕ)
    (b : Fin 16) (i : Source m) (q : ShortHeader.Query m)

local notation "Tuple" => Decor P X δ H D (TurnRead.rules k)

theorem role_bits : Bits (role C u b i q : Test Tuple).read := by
  rcases i with ⟨d,t|t|⟨t,l⟩⟩
  · exact Rising.read_bits C u b d t _ _ _
  · dsimp only [role,PairRead.downTest]
    by_cases h : b.val < 3 ∧ t.val ≤ m - d.val/2
    · rw [if_pos h]
      exact PairRead.testAt_bits _ _ _ _ _ _
    rw [if_neg h]
    exact Bits.constant (Bit.indicator _)
  exact PairRead.testAt_bits _ _ _ _ _ _

theorem role_states : (role C u b i q : Test Tuple).states ≤ 2^5 := by
  rcases i with ⟨d,t|t|⟨t,l⟩⟩
  · exact Rising.read_states C u b d t _ _ _
  · dsimp only [role,PairRead.downTest]
    split
    · exact PairRead.testAt_states _ _ _ _ _ _
    rw [Test.states_fixed]
    decide
  exact PairRead.testAt_states _ _ _ _ _ _

theorem single_bits (v : Tuple) : Bits (single v b i q).read := by
  unfold single
  by_cases h : (Decorated.src v).2.isSome
  · rw [if_pos h]
    exact role_bits _ _ _ _ _
  rw [if_neg h]
  exact Bits.constant (Bit.indicator _)

theorem single_states (v : Tuple) : (single v b i q).states ≤ 2^5 := by
  unfold single
  split
  · exact role_states _ _ _ _ _
  rw [Test.states_fixed]
  decide

end IntervalSums.TurnRead.Physical.Build.Closed.Position
