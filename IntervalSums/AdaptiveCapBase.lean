/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AdaptiveTokens
public import IntervalSums.CutCommonWord

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# An interval recursion with a local acyclic scan at each pivot

A rule either opens a batch at a pivot, adds one interval, or closes the
batch and recurses on the strict children. A zero multiplicity implements
a scan arc without an insertion. Letters may be interleaved freely.
-/
namespace IntervalSums.Adaptive.Cap
open CutCommonWord
variable {S R A : Type} {n : ℕ}

inductive Cmd
  | start (j : ℕ)
  | add (j : ℕ) (I : Cell) (k : ℕ)
  | finish (j : ℕ)
deriving Repr, DecidableEq

namespace Cmd

def pivot : Cmd → ℕ
  | start j | add j _ _ | finish j => j

def weight (c : Cmd) (z : ℕ) : ℕ :=
  match c with
  | add _ I k => if I.Has z then k else 0
  | _ => 0

def done (c : Cmd) (z : ℕ) : ℕ :=
  match c with
  | finish j => if z = j then 1 else 0
  | _ => 0

def Form (c : Cmd) (K : Cell) (p : Option ℕ) : Prop :=
  match c with
  | start j => p = none ∧ K.Has j
  | add j I _ => p = some j ∧ I.Has j ∧ I.Sub K
  | finish j => p = some j ∧ K.Has j

def Child (c : Cmd) (K L : Cell) (q : Option ℕ) : Prop :=
  match c with
  | start j | add j _ _ => L = K ∧ q = some j
  | finish j => q = none ∧ ∀ z, L.Has z → Batch.Towards K j (decide (j < L.a)) z
end Cmd

def atK (K : Cell) (z : ℕ) := if K.Has z then 1 else 0

def owned (slot : S → Cell) : List (S ⊕ A) → ℕ → ℕ
  | [], _ => 0
  | .inl s :: ps, z => atK (slot s) z + owned slot ps z
  | .inr _ :: ps, z => owned slot ps z

/-- The accounting identity in 'cover' ensures that each position is
tested exactly once at a finish, including when a child is absent. -/
structure Layout (G : Grammar S R A) (n : ℕ) where
  slot : S → Cell
  phase : S → Option ℕ
  op : R → Cmd
  root : ∀ s, G.root s → slot s = ⟨1,n⟩ ∧ phase s = none
  sub : ∀ s, (slot s).Sub ⟨1,n⟩
  form : ∀ t, (op t).Form (slot (G.src t)) (phase (G.src t))
  child : ∀ t s, .inl s ∈ G.parts t →
    (op t).Child (slot (G.src t)) (slot s) (phase s)
  cover : ∀ t z, owned slot (G.parts t) z + (op t).done z = atK (slot (G.src t)) z

structure Config (n : ℕ) where
  C : ℕ
  h : ℕ
  T : ℕ
  u : ℕ → ℕ
  hc : 0 < C
  fit : n ≤ 2 ^ h
  bound : ∀ z, 1 ≤ z → z ≤ n → u z ≤ T

variable {G : Grammar S R A} (L : Layout G n)

/-- Exact load of a sequence of scan operations, including repeated visits. -/
def Layout.load (ts : List R) (z : ℕ) : ℕ :=
  (ts.map (fun t => (L.op t).weight z)).sum

def Layout.Safe (P : Config n) (δ : ℕ) (ts : List R) : Prop :=
  ∀ z, 1 ≤ z → z ≤ n → L.load ts z + δ ≤ P.u z

end IntervalSums.Adaptive.Cap
