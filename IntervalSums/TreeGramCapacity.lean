/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.TreeGramBounds

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Size certificates for weighted tree automata

A capacity is an upper bound on the number of tuple occurrences below
a grammar state, verified on each tuple whose children all have derivations.
The denominator and the bound on local numerators are shared by all
weights. They need not be the smallest possible choices.
-/
namespace IntervalSums.Flow.TreeGram
open Finset
variable {S T Q R : Type} {D b N : ℕ} {G : System S T} {A : Automaton T Q}

def Productive (G : System S T) (s : S) := ∃ x, G.Valid s x

/-- A local certificate of polynomial derivation size when N is polynomial. -/
structure Capacity (G : System S T) (N : ℕ) where
  size : S → ℕ
  pos : ∀ s, 0 < size s
  le : ∀ s, size s ≤ N
  fits : ∀ t, match G.kids t with
    | .leaf => True
    | .unary i => Productive G i → size i < size (G.src t)
    | .split i j => Productive G i → Productive G j → size i + size j < size (G.src t)

namespace Capacity

variable (C : Capacity G N)

theorem unary {t : T} {i : S} (h : G.kids t = .unary i) (hi : Productive G i) :
    C.size i ≤ C.size (G.src t) - 1 := by
  have he := C.fits t
  rw [h] at he
  exact Nat.le_sub_one_of_lt (he hi)

theorem split {t : T} {i j : S} (h : G.kids t = .split i j) (hi : Productive G i) (hj : Productive G j) :
    C.size i + C.size j ≤ C.size (G.src t) - 1 := by
  have he := C.fits t
  rw [h] at he
  exact Nat.le_sub_one_of_lt (he hi hj)

theorem valid {s : S} {x : Tree T} (h : G.Valid s x) :
    x.score (fun _ => (1:ℕ)) ≤ C.size s := by
  induction h with
  | leaf t _ => exact C.pos _
  | unary t h hx ih =>
    rw [Tree.score]
    have := C.unary h ⟨_,hx⟩
    have := C.pos (G.src t)
    omega
  | split t h hx hy ih jh =>
    rw [Tree.score]
    have := C.split h ⟨_,hx⟩ ⟨_,hy⟩
    have := C.pos (G.src t)
    omega

end Capacity

structure Weights (A : Automaton T Q) (D b : ℕ) : Prop where
  leaf : ∀ t q, Bound D 1 b (A.leaf t q)
  unary : ∀ t q i, Bound D 1 b (A.unary t q i)
  split : ∀ t q i j, Bound D 1 b (A.split t q i j)
  final : ∀ q, Bound D 1 b (A.final q)

theorem Bound.pair {x y : ℚ} (h : Bound D 1 b x) (g : Bound D 1 b y) :
    Bound (D^2) 1 (b^2) (x*y) := by
  obtain ⟨z,hz,he⟩ := h.mul g
  refine ⟨z,?_,?_⟩
  · rw [hz,Nat.cast_pow,pow_one]
  rw [pow_two]
  exact he

theorem Weights.tensor {B : Automaton T R} (ha : Weights A D b) (hb : Weights B D b) :
    Weights (A.tensor B) (D^2) (b^2) where
  leaf t q := (ha.leaf t q.1).pair (hb.leaf t q.2)
  unary t q i := (ha.unary t q.1 i.1).pair (hb.unary t q.2 i.2)
  split t q i j := (ha.split t q.1 i.1 j.1).pair (hb.split t q.2 i.2 j.2)
  final q := (ha.final q.1).pair (hb.final q.2)

/-- b also absorbs the fan-in of an individual summation. -/
structure Data (G : System S T) (A : Automaton T Q) [Fintype S] [Fintype T]
    [Fintype Q] (D b : ℕ) : Prop where
  pos : 0 < D
  den : D ≤ b
  states : Fintype.card S ≤ b
  labels : Fintype.card T ≤ b
  width : Fintype.card Q ≤ b
  weights : Weights A D b

variable [Fintype S] [Fintype T] [Fintype Q]

theorem Data.one (h : Data G A D b) : 1 ≤ b := h.pos.trans_le h.den

theorem Data.tensor [Fintype R] {B : Automaton T R} (ha : Data G A D b) (hb : Data G B D b) :
    Data G (A.tensor B) (D^2) (b^2) where
  pos := pow_pos ha.pos _
  den := Nat.pow_le_pow_left ha.den _
  states := ha.states.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  labels := ha.labels.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  width := by rw [Fintype.card_prod,pow_two]; exact Nat.mul_le_mul ha.width hb.width
  weights := ha.weights.tensor hb.weights

end IntervalSums.Flow.TreeGram
