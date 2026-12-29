/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramLeafBatch
public import IntervalSums.GramWeights

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Integral weights for the row automata

All transition and terminal weights of a physical row automaton are
zero or one. Parallel evaluation and disjoint sums preserve this property.
-/
namespace IntervalSums.Flow.TreeGram
open Finset Automaton

def Bit (x : ℚ) : Prop := x = 0 ∨ x = 1

namespace Bit
variable {x y : ℚ}

theorem zero : Bit 0 := Or.inl rfl
theorem one : Bit 1 := Or.inr rfl

theorem mul (hx : Bit x) (hy : Bit y) : Bit (x*y) := by
  rcases hx with rfl|rfl <;> simp only [one_mul,zero_mul]
  · exact zero
  exact hy

theorem indicator (p : Prop) [Decidable p] : Bit (if p then 1 else 0) := by
  split
  · exact one
  exact zero

theorem prod {J : Type} {s : Finset J} {f : J → ℚ} (hf : ∀ i ∈ s, Bit (f i)) :
    Bit (∏ i ∈ s, f i) := by
  by_cases he : ∀ i ∈ s, f i = 1
  · exact Or.inr (prod_eq_one he)
  push Not at he
  obtain ⟨i,hi,h⟩ := he
  exact Or.inl (prod_eq_zero hi ((hf i hi).resolve_right h))

theorem bound {d b : ℕ} (hx : Bit x) (hd : 0 < d) (hb : d ≤ b) : Bound d 1 b x := by
  rcases hx with rfl|rfl
  · exact Bound.zero
  exact Bound.unit hd hb

end Bit

structure Bits {T Q : Type} (A : Automaton T Q) : Prop where
  leaf : ∀ t u, Bit (A.leaf t u)
  unary : ∀ t u v, Bit (A.unary t u v)
  split : ∀ t u v w, Bit (A.split t u v w)
  final : ∀ u, Bit (A.final u)

namespace Bits

variable {T Q R J : Type} {A : Automaton T Q} {B : Automaton T R}

theorem weights {d b : ℕ} (h : Bits A) (hd : 0 < d) (hb : d ≤ b) : Weights A d b :=
  ⟨fun t u => (h.leaf t u).bound hd hb,
   fun t u v => (h.unary t u v).bound hd hb,
   fun t u v w => (h.split t u v w).bound hd hb,
   fun u => (h.final u).bound hd hb⟩

theorem scale (h : Bits A) {x : ℚ} (hx : Bit x) : Bits (A.scale x) :=
  ⟨h.leaf,h.unary,h.split,fun u => hx.mul (h.final u)⟩

theorem constant {x : ℚ} (hx : Bit x) : Bits (Automaton.constant (T := T) x) :=
  ⟨fun _ _ => Bit.one,fun _ _ _ => Bit.one,fun _ _ _ _ => Bit.one,fun _ => hx⟩

theorem additive {f : T → ℚ} (h : ∀ t, Bit (f t)) : Bits (Automaton.additive f) := by
  constructor
  · intro t i
    cases i
    · exact Bit.one
    exact h t
  · intro t i j
    cases i <;> cases j <;> first | exact Bit.zero | exact Bit.one | exact h t
  · intro t i j k
    cases i <;> cases j <;> cases k <;> first | exact Bit.zero | exact Bit.one | exact h t
  exact fun _ => Bit.indicator _

variable {S : J → Type} {D : ∀ i, Automaton T (S i)}

theorem sumOf [DecidableEq J] (h : ∀ i, Bits (D i)) : Bits (Automaton.sumOf D) := by
  constructor
  · exact fun t u => (h _).leaf t u.snd
  · intro t u v
    dsimp only [Automaton.sumOf]
    split
    · exact (h _).unary _ _ _
    exact Bit.zero
  · intro t u v w
    dsimp only [Automaton.sumOf]
    split_ifs
    · exact (h _).split _ _ _ _
    all_goals exact Bit.zero
  exact fun u => (h _).final u.snd

theorem productOf [Fintype J] (h : ∀ i, Bits (D i)) : Bits (Automaton.productOf D) :=
  ⟨fun _ _ => Bit.prod (fun i _ => (h i).leaf _ _),
   fun _ _ _ => Bit.prod (fun i _ => (h i).unary _ _ _),
   fun _ _ _ _ => Bit.prod (fun i _ => (h i).split _ _ _ _),
   fun _ => Bit.prod (fun i _ => (h i).final _)⟩

theorem slice {f g : T → ℚ} (hf : ∀ t, Bit (f t)) (hg : ∀ t, Bit (g t)) :
    Bits (Automaton.slice f g) := by
  constructor
  · intro t u
    rcases u with _|(_|_) <;> first | exact Bit.one | exact hg t | exact (hf t).mul (hg t)
  · intro t u v
    rcases u with _|(_|_) <;> rcases v with _|(_|_) <;>
      first | exact Bit.zero | exact Bit.one | exact hg t | exact (hf t).mul (hg t)
  · intro t u v w
    rcases u with _|(_|_) <;> rcases v with _|(_|_) <;> rcases w with _|(_|_) <;>
      first | exact Bit.zero | exact Bit.one | exact hg t | exact (hf t).mul (hg t)
  exact fun _ => Bit.indicator _

open Decorated
variable {n H E k : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} (t : Fin (n+1)) (h : ℕ) (s : Finset J)
    (d i : J → ℕ) {f : J → ℕ → ℚ}

theorem markBatch (hf : ∀ j ∈ s, ∀ a, Bit (f j a)) :
    Bits (Automaton.markBatch (P := P) (X := X) (δ := δ) (H := H) (D := E) (k := k)
      t h s d i f) := by
  apply slice
  · intro v
    unfold priceAt
    dsimp only
    split
    · exact Bit.zero
    exact Bit.indicator _
  intro v
  apply Bit.prod
  intro j hj
  unfold terminal
  split
  · exact hf j hj _
  exact Bit.one

end Bits
end IntervalSums.Flow.TreeGram

namespace IntervalSums.Anchor.Subdivision.Slice.Row
open Classical Flow.TreeGram

variable {a D d f s b U : ℕ} {hU : 0 < U} {c : Cell}
    (u : Row a D d f c s b U) (t : Comparison.Seed U hU)
    {n H E k : ℕ} {S A I Z : Type} {P : Instance n A S I Z}
    {X : Fin n → A → ℕ} {δ : ℝ} (T : ℕ → ℝ) (r : Fin (n+1)) (h l o : ℕ)

theorem readerBelow_bits :
    Bits (u.readerBelow (P := P) (X := X) (δ := δ) (H := H) (E := E) (k := k)
      t T r h l o) := by
  apply Bits.sumOf
  intro v
  apply Bits.scale
  · apply Bits.markBatch
    intro j hj i
    exact Bit.indicator _
  exact Bit.indicator _

end IntervalSums.Anchor.Subdivision.Slice.Row
