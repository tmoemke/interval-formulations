/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AnchorSublist
public import IntervalSums.EnumerateProduct

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Parsing the packed subdivision forest

A shape consists of a fork tag followed by two shapes, or a leaf
tag followed by a unary number. Parsing returns the unread suffix,
so the left and right tree can share a single padded tape.
-/
namespace IntervalSums.Anchor.Shape

def readUnary : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: v => some (0,v)
  | true :: v => (readUnary v).map fun t => (t.1+1,t.2)

theorem readUnary_emit (n : ℕ) (v : List Bool) :
    readUnary (unary n v) = some (n,v) := by
  induction n <;> simp [unary,readUnary, *]

def parse : ℕ → List Bool → Option (Shape × List Bool)
  | 0, _ => none
  | _+1, [] => none
  | _+1, false :: v => (readUnary v).map fun t => (.leaf t.1,t.2)
  | fuel+1, true :: v => do
    let (l,w) ← parse fuel v
    let (r,u) ← parse fuel w
    return (.fork l r,u)

theorem parse_emit (x : Shape) (v : List Bool) {fuel : ℕ} (h : x.nodes < fuel) :
    parse fuel (x.emit v) = some (x,v) := by
  induction x generalizing fuel v with
  | leaf n =>
    cases fuel
    · omega
    simp [emit,parse,readUnary_emit]
  | fork l r hl hr =>
    cases fuel
    · omega
    unfold nodes at h
    rw [emit,parse,hl _ (by omega)]
    rename_i k
    simp [hr v (fuel := k) (by omega)]

theorem unary_consumed {v w : List Bool} {n : ℕ} (h : readUnary v = some (n,w)) :
    v = unary n w := by
  induction v generalizing n with
  | nil => contradiction
  | cons b v ih =>
    cases b
    · rw [readUnary] at h
      cases h
      rfl
    rw [readUnary,Option.map_eq_some_iff] at h
    obtain ⟨⟨j,u⟩,hj,e⟩ := h
    cases e
    rw [ih hj]
    rfl

theorem consumed {fuel : ℕ} {v w : List Bool} {x : Shape} (h : parse fuel v = some (x,w)) :
    v = x.emit w := by
  induction fuel generalizing v w x with
  | zero => contradiction
  | succ fuel ih =>
    rcases v with _|⟨_|_,v⟩
    · contradiction
    · rw [parse,Option.map_eq_some_iff] at h
      obtain ⟨⟨j,u⟩,hj,e⟩ := h
      cases e
      rw [unary_consumed hj]
      rfl
    rw [parse] at h
    cases hl : parse fuel v with
    | none => simp [hl] at h
    | some a =>
      obtain ⟨l,u⟩ := a
      cases hr : parse fuel u with
      | none => simp [hl,hr] at h
      | some b =>
        obtain ⟨r,z⟩ := b
        simp [hl,hr] at h
        obtain ⟨rfl,rfl⟩ := h
        rw [ih hl,ih hr]
        rfl

end IntervalSums.Anchor.Shape

namespace IntervalSums.Anchor.Description
open Finset

variable {a s D u b : ℕ}

theorem size_mono (x : Description a s D) (hs : s ≤ u) (hu : 0 < u)
    (hD : 0 < D) (hb : 2^a ≤ u*2^b) :
    x.left.nodes + x.right.nodes ≤ nodeBound (2^a) u b := by
  let M := max x.left.height x.right.height
  have hh (i : ℕ) : x.left.level i + x.right.level i ≤ 2 ^ (i+1) ∧
      x.left.level i + x.right.level i ≤ u :=
    ⟨(Nat.add_le_add (x.left.level_pow i) (x.right.level_pow i)).trans_eq
       (by rw [pow_succ]; ring),
     (Nat.add_le_add (Shape.level_marks x.pruned.1 i)
       (Shape.level_marks x.pruned.2 i)).trans (x.marked.trans_le hs)⟩
  have hp := prune_bound hu hD hb M (fun i => x.left.level i + x.right.level i)
    (fun i _ => hh i) (fun j _ => ⟨(x.deep j).selected.trans hs,(x.deep j).groups⟩)
  rwa [sum_add_distrib, x.left.sum_level (by unfold M; omega),
    x.right.sum_level (by unfold M; omega)] at hp

abbrev Tape (a u b : ℕ) := Fin (lengthBound a u b) → Bool

def parse (w : Tape a u b) : Option (Shape × Shape) := do
  let (l,v) ← Shape.parse (lengthBound a u b) (List.ofFn w)
  let (r,_) ← Shape.parse (lengthBound a u b) v
  return (l,r)

theorem parse_complete (x : Description a s D) (hs : s ≤ u) (hu : 0 < u)
    (hD : 0 < D) (hb : 2^a ≤ u*2^b) :
    ∃ w : Tape a u b, parse w = some (x.left,x.right) := by
  have hc := x.size_mono hs hu hD hb
  let v := List.replicate (lengthBound a u b - (x.raw []).length) false
  let w := x.raw v
  have hw : w.length = lengthBound a u b := by
    rw [show w = x.raw v from rfl,raw_size]
    unfold v
    rw [List.length_replicate,raw_size,List.length_nil]
    unfold lengthBound
    omega
  suffices he : ∃ t : Tape a u b, List.ofFn t = w by
    obtain ⟨t,ht⟩ := he
    have hl : x.left.nodes < lengthBound a u b := by unfold lengthBound; omega
    have hr : x.right.nodes < lengthBound a u b := by unfold lengthBound; omega
    refine ⟨t,?_⟩
    rw [parse,ht]
    simp [w,raw,Shape.parse_emit _ _ hl,Shape.parse_emit _ _ hr]
  change ∃ t : Fin (lengthBound a u b) → Bool, List.ofFn t = w
  generalize lengthBound a u b = k at hw ⊢
  subst k
  exact ⟨w.get,List.ofFn_get _⟩

end IntervalSums.Anchor.Description
