/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AnchorPrune
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Fintype.Vector
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Encoding pruned anchor descriptions

An empty leaf represents a missing child. Leaves record selected counts in
unary. The ordered paths from the two header cells locate all retained
coarse cells. We store the chosen mark indices and the two local offsets
or a flag for each mark. Consistency checks can only shrink this space.
-/

namespace IntervalSums.Anchor
open Finset

inductive Shape where
  | leaf (selected : ℕ)
  | fork (left right : Shape)

namespace Shape

def marks : Shape → ℕ
  | .leaf n => n
  | .fork l r => l.marks + r.marks

def nodes : Shape → ℕ
  | .leaf _ => 0
  | .fork l r => l.nodes + r.nodes + 1

def height : Shape → ℕ
  | .leaf _ => 0
  | .fork l r => max l.height r.height + 1

def level : Shape → ℕ → ℕ
  | .leaf _, _ => 0
  | .fork _ _, 0 => 1
  | .fork l r, i+1 => l.level i + r.level i

def Pruned : Shape → Prop
  | .leaf _ => True
  | .fork l r => 0 < l.marks + r.marks ∧ l.Pruned ∧ r.Pruned

theorem level_pow (x : Shape) (i : ℕ) : x.level i ≤ 2 ^ i := by
  induction x generalizing i with
  | leaf => simp [level]
  | fork l r hl hr =>
    cases i with
    | zero => simp [level]
    | succ i =>
      rw [level, pow_succ]
      exact (Nat.add_le_add (hl i) (hr i)).trans_eq (by ring)

theorem level_marks {x : Shape} (h : x.Pruned) (i : ℕ) : x.level i ≤ x.marks := by
  induction x generalizing i with
  | leaf => simp [level]
  | fork l r hl hr =>
    cases i with
    | zero => exact h.1
    | succ i => exact Nat.add_le_add (hl h.2.1 i) (hr h.2.2 i)

theorem sum_level (x : Shape) {k : ℕ} (h : x.height ≤ k) :
    ∑ i ∈ range k, x.level i = x.nodes := by
  induction x generalizing k with
  | leaf => simp [level, nodes]
  | fork l r hl hr =>
    rw [height] at h
    cases k with
    | zero => omega
    | succ k =>
      rw [sum_range_succ']
      simp only [level, sum_add_distrib, hl (by omega : l.height ≤ k),
        hr (by omega : r.height ≤ k), nodes]

def unary : ℕ → List Bool → List Bool
  | 0, v => false :: v
  | n+1, v => true :: unary n v

def emit : Shape → List Bool → List Bool
  | .leaf n, v => false :: unary n v
  | .fork l r, v => true :: l.emit (r.emit v)

theorem unary_size (n : ℕ) (v : List Bool) : (unary n v).length = n + 1 + v.length := by
  induction n <;> simp only [unary, List.length_cons, *] <;> omega

theorem size (x : Shape) (v : List Bool) :
    (x.emit v).length = 3 * x.nodes + x.marks + 2 + v.length := by
  induction x generalizing v <;>
    simp only [emit, List.length_cons, nodes, marks, unary_size, *] <;> omega

theorem unary_unique {n m : ℕ} {u v : List Bool} (he : unary n u = unary m v) :
    n = m ∧ u = v := by
  induction n generalizing m with
  | zero => cases m <;> simp [unary] at * ; assumption
  | succ n ih =>
    cases m with
    | zero => simp [unary] at he
    | succ m =>
      have hh := ih (List.cons.inj he).2
      exact ⟨congrArg Nat.succ hh.1, hh.2⟩

theorem unique {x y : Shape} {u v : List Bool} (he : x.emit u = y.emit v) :
    x = y ∧ u = v := by
  induction x generalizing y u v with
  | leaf n =>
    cases y with
    | leaf m =>
      obtain ⟨rfl, rfl⟩ := unary_unique (List.cons.inj he).2
      exact ⟨rfl, rfl⟩
    | fork => simp [emit] at he
  | fork l r hl hr =>
    cases y with
    | leaf => simp [emit] at he
    | fork a b =>
      obtain ⟨rfl, he'⟩ := hl (List.cons.inj he).2
      obtain ⟨rfl, rfl⟩ := hr he'
      exact ⟨rfl, rfl⟩

end Shape

abbrev Offset (D : ℕ) := Option (Fin (D^4) × Fin (D^4))

structure Description (m s D : ℕ) where
  left : Shape
  right : Shape
  marked : left.marks + right.marks = s
  pruned : left.Pruned ∧ right.Pruned
  deep : ∀ j, SplitLevel (2^m) s D j (left.level (m+j) + right.level (m+j))
  indices : ListCode.Lists s (2^m)
  offsets : Fin s → Offset D

namespace Description
variable {m s D b d : ℕ}

theorem size_le (x : Description m s D) (hs : 0 < s) (hD : 0 < D) (hb : 2^m ≤ s * 2^b) :
    x.left.nodes + x.right.nodes ≤ nodeBound (2^m) s b := by
  let M := max x.left.height x.right.height
  have hh (i : ℕ) : x.left.level i + x.right.level i ≤ 2 ^ (i+1) ∧
      x.left.level i + x.right.level i ≤ s :=
    ⟨(Nat.add_le_add (x.left.level_pow i) (x.right.level_pow i)).trans_eq
       (by rw [pow_succ]; ring),
     (Nat.add_le_add (Shape.level_marks x.pruned.1 i)
       (Shape.level_marks x.pruned.2 i)).trans_eq x.marked⟩
  have hp := prune_bound hs hD hb M (fun i => x.left.level i + x.right.level i)
    (fun i _ => hh i) (fun j _ => x.deep j)
  rwa [sum_add_distrib, x.left.sum_level (by unfold M; omega),
    x.right.sum_level (by unfold M; omega)] at hp

def lengthBound (m s b : ℕ) := 3 * nodeBound (2^m) s b + s + 4

def raw (x : Description m s D) (v : List Bool) := x.left.emit (x.right.emit v)

theorem raw_size (x : Description m s D) (v : List Bool) :
    (x.raw v).length = 3 * (x.left.nodes + x.right.nodes) + s + 4 + v.length := by
  rw [raw, Shape.size, Shape.size]
  have := x.marked
  omega

def padded (hs : 0 < s) (hD : 0 < D) (hb : 2^m ≤ s * 2^b)
    (x : Description m s D) : List.Vector Bool (lengthBound m s b) :=
  ⟨x.raw (List.replicate (lengthBound m s b - (x.raw []).length) false), by
    rw [raw_size, List.length_replicate, raw_size, List.length_nil]
    have := x.size_le hs hD hb
    unfold lengthBound
    omega⟩

abbrev Target (m s D b : ℕ) :=
  (Fin (lengthBound m s b) → Bool) × ListCode.Code s s b × (Fin s → Offset D)

def encode (hs : 0 < s) (hD : 0 < D) (hb : 2^m ≤ s * 2^b)
    (x : Description m s D) : Target m s D b :=
  ((x.padded hs hD hb).get, ListCode.encode s b x.indices, x.offsets)

theorem encode_injective (hs : 0 < s) (hD : 0 < D) (hb : 2^m ≤ s * 2^b) :
    Function.Injective (encode hs hD hb) := by
  intro x y he
  obtain ⟨h0, h1⟩ := Prod.mk.inj he
  have hp := List.Vector.ext (congrFun h0)
  have he' := congrArg List.Vector.toList hp
  simp only [padded, List.Vector.toList_mk, raw] at he'
  obtain ⟨hl, ht⟩ := Shape.unique he'
  have hr := (Shape.unique ht).1
  obtain ⟨hi, ho⟩ := Prod.mk.inj h1
  have hm := ListCode.encode_injective hb hi
  cases x
  cases y
  congr

theorem offset_card (hd : D ≤ 2 ^ d) : Fintype.card (Offset D) ≤ 2 ^ (8 * d + 1) := by
  simp only [Offset, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  have h := Nat.pow_le_pow_left hd 4
  calc
    _ ≤ (2 ^ d) ^ 4 * (2 ^ d) ^ 4 + 1 := Nat.add_le_add_right (Nat.mul_le_mul h h) _
    _ = 2 ^ (8*d) + 1 := by rw [← pow_mul, ← pow_add]; congr 2; ring
    _ ≤ _ := by rw [pow_succ]; have := Nat.two_pow_pos (8*d); omega

def bits (m s b d : ℕ) := s * (4*b + 8*d + 14) + 24 * Nat.sqrt (2^m * s)

theorem target_card (m b : ℕ) (hs : 0 < s) (hd : D ≤ 2 ^ d) :
    Fintype.card (Target m s D b) ≤ 2 ^ bits m s b d := by
  simp only [Target, ListCode.Code, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool]
  apply le_trans (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (offset_card hd) s)))
  simp only [← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold lengthBound nodeBound bits
  nlinarith

/-- An injective encoding in the requested number of bits for *any*
selected subset. One may take b and d minimal under the two inequalities. -/
theorem encoding (hs : 0 < s) (hD : 0 < D) (hb : 2^m ≤ s * 2^b) (hd : D ≤ 2^d) :
    Nonempty (Description m s D ↪ (Fin (bits m s b d) → Bool)) := by
  have hc : Fintype.card (Target m s D b) ≤ Fintype.card (Fin (bits m s b d) → Bool) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    exact target_card _ _ hs hd
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  exact ⟨(⟨_, encode_injective hs hD hb⟩ : Description m s D ↪ _).trans f⟩

/-- Even allowing all q positions rather than just the q−1 internal marks,
the whole description fits in q·(38 + 8d) bits. -/
theorem full_encoding (m : ℕ) (hD : 0 < D) (hd : D ≤ 2^d) :
    Nonempty (Description m (2^m) D ↪ (Fin (2^m * (38 + 8*d)) → Bool)) := by
  have he := encoding (Nat.two_pow_pos m) hD
    (show 2^m ≤ 2^m * 2^0 by simp) hd
  rw [bits, Nat.sqrt_eq, show 2^m * (4 * 0 + 8*d + 14) + 24 * 2^m =
    2^m * (38 + 8*d) by ring] at he
  exact he

theorem internal_encoding (m : ℕ) (hm : 2 ≤ 2^m) (hD : 0 < D) (hd : D ≤ 2^d) :
    Nonempty (Description m (2^m-1) D ↪ (Fin (2^m * (42 + 8*d)) → Bool)) := by
  obtain ⟨f⟩ := encoding (show 0 < 2^m-1 by omega) hD
    (show 2^m ≤ (2^m-1) * 2^1 by omega) hd
  have hh : Nat.sqrt (2^m * (2^m-1)) ≤ 2^m := by
    have hh := Nat.sqrt_le_sqrt (Nat.mul_le_mul_left (2^m) (Nat.sub_le (2^m) 1))
    rwa [Nat.sqrt_eq] at hh
  have ht : bits m (2^m-1) 1 d ≤ 2^m * (42 + 8*d) := by
    unfold bits
    apply (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
      (Nat.mul_le_mul_left _ hh)).trans_eq
    ring
  exact ⟨f.trans (Function.Embedding.nonempty_of_card_le
    (β := (Fin (2^m * (42 + 8*d)) → Bool)) (by
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
      exact Nat.pow_le_pow_right (by decide) ht)).some⟩

end Description
end IntervalSums.Anchor
