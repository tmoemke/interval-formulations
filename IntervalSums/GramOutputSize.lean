/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramOutput
public import IntervalSums.GramRationalSize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# State bound for the reported score

Both source tests have constant size. Dependence on the number of
marks enters only through the two raw counts.
-/
namespace IntervalSums.Signed.Gram.Literal
open Flow Flow.TreeGram.Automaton Enumerate TurnRead.Physical.Direct
  Upper.NamedKey.ExpandedPositions

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {n H D k m : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} {w : Z → ℝ} {L : Levels I H}
    (F : PriceData P L w) (z : Z) (t : Fin (n+1)) (h : ℕ)
    (u : Bool → Fin (n+1)) (T : ℕ → ℚ) (M : ℕ) (τ : Tag n m)

local notation "Tuple" => Decor P X δ H D (TurnRead.rules k)

def countLimit (n m : ℕ) :=
  1 + 2^m * (((10*n + 2) * (10*n*2) * (2^(2^m) * 2^(2^m))) * 3)

def readerLimit (n m : ℕ) :=
  2 * (4 * (2 * ((27 * 27) * (2 * (countLimit n m * countLimit n m)))))

def outputLimit (n m : ℕ) :=
  (9 * (2^Full.cap m) * (2^m)^3 * (n+1)^6) * readerLimit n m

theorem tag_count (n m : ℕ) :
    Fintype.card (Tag n m) = 9 * (2^Full.cap m) * (2^m)^3 * (n+1)^6 := by
  simp [Tag,Span]
  ring

theorem choice_states (b : Bool) :
    (choiceTest t h (u b) T M (τ.2.2.2.2.1 b) τ.2.2.2.2.2 τ.2.1 b (τ.1 b) : Test Tuple).states ≤
      27 := by
  have he : (selfTest t h (u b) T M (τ.2.2.2.2.1 b) τ.2.2.2.2.2 m : Test Tuple).states = 2 :=
    Fintype.card_bool
  have hr : (otherTest t h (u b) T M (τ.2.2.2.2.1 b) τ.2.2.2.2.2 τ.2.1 b : Test Tuple).states =
      8 := by
    change Fintype.card (Bool × Bool × Bool) = _
    simp
  unfold choiceTest choose
  split <;> simp [he,hr]

variable [Fintype I] (E : Heights n I H) (ht : ∀ i, (T i : ℝ) = E.T h i)
    (hn : 0 < n)

include ht hn in
theorem count_states (b : Bool) :
    (rawTest (u b) h T M (Raw.distance H m h τ.2.1 τ.1 b)
        (τ.2.2.2.2.1 b) τ.2.2.2.2.2 (τ.2.2.2.1 b).val : Test Tuple).states ≤ countLimit n m := by
  let s := τ.2.2.2.2.1 b
  let v := τ.2.2.2.2.2
  have hf : 2^depth T s v ≤ 10*n :=
    Raw.rootWidth_le E h T ht hn _ _ _ _ (Nat.succ_le_succ (Nat.le_of_lt_succ s.2.isLt))
      (Nat.succ_le_succ (Nat.le_of_lt_succ v.2.isLt))
  have hl := (Nat.lt_two_pow_self (n := depth T s v)).le.trans hf
  refine (raw_states ..).trans ?_
  unfold countLimit
  rw [pow_succ 2 (depth T _ _)]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.add_le_add_right hl _) (Nat.mul_le_mul_right _ hf))))) _

include ht hn in
theorem reader_states :
    (reader t h u T M τ : Test Tuple).states ≤ readerLimit n m := by
  have hc := choice_states (P:=P) (X:=X) (δ:=δ) (H:=H) (D:=D) (k:=k) t h u T M τ
  have hd := count_states (P:=P) (X:=X) (δ:=δ) (D:=D) (k:=k) h u T M τ E ht hn
  simp only [reader,Test.states_both,picks,pair,counts,readerLimit]
  have hw : (spans h u τ : Test Tuple).states = 4 := by
    change Fintype.card (Bool × Bool) = _
    simp
  rw [hw]
  exact Nat.mul_le_mul Fintype.card_bool.le (Nat.mul_le_mul_left _
    (Nat.mul_le_mul Fintype.card_bool.le (Nat.mul_le_mul (Nat.mul_le_mul (hc false) (hc true))
      (Nat.mul_le_mul Fintype.card_bool.le (Nat.mul_le_mul (hd false) (hd true))))))

include hn in
theorem output_states (ht' : ∀ i, (T i : ℝ) = E.T (F.level z) i) (m : ℕ) :
    (output F z T M m : Test Tuple).states ≤ outputLimit n m := by
  rw [outputLimit,← tag_count,output]
  apply Test.states_total_le
  intro τ
  rw [Test.states_times]
  exact reader_states _ _ _ _ _ _ E ht' hn

end IntervalSums.Signed.Gram.Literal

