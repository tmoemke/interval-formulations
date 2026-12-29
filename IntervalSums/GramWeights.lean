/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramGrammar
public import IntervalSums.TreeGramCapacity

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Common denominator bounds for the grammar coordinates

The shift rows require a common denominator divisible by 2^K.
All added coordinates have absolute value at most one at each
transition of their respective automata.
-/
namespace IntervalSums.Flow.TreeGram

open Automaton Decorated

variable {d b : ℕ}

theorem Bound.unit (hd : 0 < d) (hb : d ≤ b) : Bound d 1 b 1 :=
  ⟨d,by push_cast; rw [pow_one,div_self (by positivity)],by simpa⟩

theorem Bound.dyadic_sub (hd : 0 < d) (hb : d ≤ b) {i : ℕ} (hi : 2^i ∣ d)
    (p : Prop) [Decidable p] :
    Bound d 1 b (1 / 2^i - if p then 1 else 0) := by
  obtain ⟨q,hq⟩ := hi
  have hp : q ≤ d := by rw [hq]; exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos i)
  have he : 1 / (2:ℚ)^i = (q:ℚ) / (d:ℚ)^1 := by
    rw [pow_one,div_eq_div_iff (by positivity) (by positivity),one_mul,mul_comm]
    exact_mod_cast hq
  split
  · refine ⟨(q:ℤ)-d,?_,by omega⟩
    rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,sub_div,← he,pow_one,
      div_self (by positivity)]
  exact ⟨q,by simpa using he,by simpa using hp.trans hb⟩


namespace Weights

variable {T : Type} (hd : 0 < d) (hb : d ≤ b)

include hd hb

theorem constant {x : ℚ} (hx : Bound d 1 b x) : Weights (Automaton.constant (T := T) x) d b :=
  ⟨fun _ _ => Bound.unit hd hb,fun _ _ _ => Bound.unit hd hb,fun _ _ _ _ => Bound.unit hd hb,
    fun _ => hx⟩

theorem additive {f : T → ℚ} (hf : ∀ t, Bound d 1 b (f t)) :
    Weights (Automaton.additive f) d b := by
  constructor
  · intro t q
    cases q
    · exact Bound.unit hd hb
    exact hf t
  · intro t q i
    cases q <;> cases i <;> first | exact Bound.zero | exact Bound.unit hd hb | exact hf t
  · intro t q i j
    cases q <;> cases i <;> cases j <;>
      first | exact Bound.zero | exact Bound.unit hd hb | exact hf t
  intro q
  cases q
  · exact Bound.zero
  exact Bound.unit hd hb

theorem occurrences [DecidableEq T] (t : T) : Weights (Automaton.occurrences t) d b := by
  apply additive hd hb
  intro u
  split
  · exact Bound.unit hd hb
  exact Bound.zero

variable {n H D K k : ℕ} {S A I Z B : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} {W : Rules B}


theorem emissions {f : Fin n → A → ℚ} (hf : ∀ i a, Bound d 1 b (f i a)) :
    Weights (Automaton.emissions (P := P) (X := X) (δ := δ) (H := H) (D := D) (W := W) f) d b := by
  apply additive hd hb
  intro t
  unfold emitAt
  split <;> first | exact Bound.zero | exact hf _ _

theorem letter [DecidableEq A] (i : Fin n × A) :
    Weights (Automaton.letter (P := P) (X := X) (δ := δ) (H := H) (D := D) (W := W) i) d b := by
  apply emissions hd hb
  intro _ _
  split
  · exact Bound.unit hd hb
  exact Bound.zero

variable (turn : B → Fin (2^k)) (t : Fin (n+1)) (h : ℕ)

theorem readAt {f : Fin (2^K) → ℚ} (hf : ∀ i, Bound d 1 b (f i)) :
    Weights (Automaton.readAt (P := P) (X := X) (δ := δ) (H := H) (D := D) (W := W)
      turn t h f) d b := by
  apply additive hd hb
  intro v
  unfold priceAt
  dsimp only
  split
  · exact Bound.zero
  split
  · exact hf _
  exact Bound.zero


theorem shiftSlack (hK : 2^K ∣ d) (j : Bool × Fin K) :
    Weights (Automaton.shiftSlack (P := P) (X := X) (δ := δ) (H := H) (D := D) (W := W)
      turn t h j) d b := by
  apply readAt hd hb
  intro i
  exact Bound.dyadic_sub hd hb ((Nat.pow_dvd_pow 2 j.2.isLt.le).trans hK) _

end Weights
end IntervalSums.Flow.TreeGram

namespace IntervalSums.Signed.Gram.Grammar

open Decorated Flow Flow.TreeGram Flow.TreeGram.Automaton

variable {n H D K k d b : ℕ} {S A I Z C B : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} {W : Rules B}
    (turn : B → Fin (2^k)) (M : C → Test (Decor P X δ H D W))
    (Y : Z → Test (Decor P X δ H D W))

theorem weights [DecidableEq A] (hd : 0 < d) (hb : d ≤ b) (hK : 2^K ∣ d)
    (hm : ∀ c, Weights (M c).read d b) (hy : ∀ z, Weights (Y z).read d b)
    (i : Index C A Z n H K) :
    Weights (tests turn M Y i).read d b := by
  rcases i with _|((c|j)|(i|z))
  · exact Weights.constant hd hb (Bound.unit hd hb)
  · exact hm c
  · exact Weights.shiftSlack hd hb turn _ _ hK _
  · exact Weights.letter hd hb i
  · exact hy z

end IntervalSums.Signed.Gram.Grammar
