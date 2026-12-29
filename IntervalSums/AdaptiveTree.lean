/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # The shared endpoint tree for Theorem 12
A true direction marks a prefix and stores its right endpoint.
All cells are inclusive. Queries may be made at arbitrary natural positions.
-/

namespace IntervalSums.Adaptive

structure Cell where
  a : ℕ
  b : ℕ
deriving DecidableEq, Repr

namespace Cell

def Has (J : Cell) (z : ℕ) := J.a ≤ z ∧ z ≤ J.b
def mid (J : Cell) := (J.a + J.b) / 2
def left (J : Cell) : Cell := ⟨J.a, J.mid⟩
def right (J : Cell) : Cell := ⟨J.mid + 1, J.b⟩
def Sub (J K : Cell) := K.a ≤ J.a ∧ J.b ≤ K.b
def Fits (J : Cell) (h : ℕ) := J.b + 1 = J.a + 2^h

theorem Has.nonempty {J : Cell} {z : ℕ} (h : J.Has z) : J.a ≤ J.b := h.1.trans h.2
theorem Has.of_sub {J K : Cell} {z : ℕ} (h : J.Has z) (e : J.Sub K) : K.Has z :=
  ⟨e.1.trans h.1, h.2.trans e.2⟩
theorem Sub.trans {I J K : Cell} (hj : I.Sub J) (hk : J.Sub K) : I.Sub K :=
  ⟨hk.1.trans hj.1, hj.2.trans hk.2⟩
theorem Fits.left {J : Cell} {h : ℕ} (e : J.Fits (h+1)) : J.left.Fits h := by
  simp only [Fits, Cell.left, mid, pow_succ] at *; omega
theorem Fits.right {J : Cell} {h : ℕ} (e : J.Fits (h+1)) : J.right.Fits h := by
  simp only [Fits, Cell.right, mid, pow_succ] at *; omega
theorem Fits.ok {J : Cell} {h : ℕ} (e : J.Fits h) : J.a ≤ J.b := by
  have := Nat.two_pow_pos h
  unfold Fits at e; omega

def test (J : Cell) (d u : Bool) (z : ℕ) : Prop :=
  if d then z ≤ (if u then J.b else J.a)
  else (if u then J.a else J.b) ≤ z

instance (J : Cell) (d u : Bool) (z : ℕ) : Decidable (J.test d u z) := by
  unfold test; infer_instance

def hit (J : Cell) (d u : Bool) (z k : ℕ) : ℕ := if J.test d u z then k else 0
@[simp] theorem hit_zero (J : Cell) (d u : Bool) (z : ℕ) : J.hit d u z 0 = 0 := by
  simp [hit]
theorem hit_add (J : Cell) (d u : Bool) (z k m : ℕ) :
    J.hit d u z (k+m) = J.hit d u z k + J.hit d u z m := by
  unfold hit; split <;> simp
theorem hit_mono {I J : Cell} (h : I.Sub J) (d u : Bool) (z k : ℕ) :
    (if u then I.hit d u z k else J.hit d u z k) ≤
    (if u then J.hit d u z k else I.hit d u z k) := by
  obtain ⟨_,_⟩ := h
  cases d <;> cases u <;> simp [hit,test] <;> split_ifs <;> omega
end Cell

/-- Only internal nodes share a cap. -/
inductive Tree where
  | nil
  | node (p s : ℕ) (l r : Tree)
deriving DecidableEq, Repr

namespace Tree
def mass : Tree → Bool → ℕ
  | nil, _ => 0
  | node p s l r, d => (if d then p else s) + l.mass d + r.mass d

def read : Tree → Cell → Bool → Bool → ℕ → ℕ
  | nil, _, _, _, _ => 0
  | node p s l r, J, d, u, z =>
     J.hit d u z (if d then p else s) + l.read J.left d u z + r.read J.right d u z

def nodes : Tree → ℕ
  | nil => 0
  | node _ _ l r => 1 + l.nodes + r.nodes

inductive Good (C : ℕ) : ℕ → Tree → Prop where
  | nil (h) : Good C h .nil
  | leaf (p s) : Good C 0 (.node p s .nil .nil)
  | branch {p s l r h} (cap : p+s ≤ C) (full : p+s < C → l = .nil ∧ r = .nil)
      (hl : Good C h l) (hr : Good C h r) : Good C (h+1) (.node p s l r)

variable {C h : ℕ} {t : Tree} {J : Cell}

theorem read_le_mass (t : Tree) (J : Cell) (d u : Bool) (z : ℕ) :
    t.read J d u z ≤ t.mass d := by
  induction t generalizing J with
  | nil => exact le_rfl
  | node p s l r il ir =>
    rw [read, mass]
    exact Nat.add_le_add (Nat.add_le_add (by unfold Cell.hit; split <;> omega)
      (il J.left)) (ir J.right)

theorem read_mono (t : Tree) (J : Cell) (u : Bool) {x y : ℕ} (xy : x ≤ y) :
    t.read J true u y ≤ t.read J true u x ∧ t.read J false u x ≤ t.read J false u y := by
  induction t generalizing J with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | node p s l r il ir =>
    constructor
    · simp only [read]
      exact Nat.add_le_add (Nat.add_le_add (by simp [Cell.hit,Cell.test]; split_ifs <;> omega)
        (il J.left).1) (ir J.right).1
    · simp only [read]
      exact Nat.add_le_add (Nat.add_le_add (by simp [Cell.hit,Cell.test]; split_ifs <;> omega)
        (il J.left).2) (ir J.right).2

theorem outside (ht : Good C h t) (J : Cell) (d u : Bool) (z : ℕ)
    (len : J.Fits h) (out : z < J.a ∨ J.b < z) :
    t.read J d u z = J.hit d u z (t.mass d) := by
  induction ht generalizing J with
  | nil => simp [read,mass]
  | leaf => simp [read,mass]
  | @branch p s l r h _ _ _ _ il ir =>
    have ok := len.ok
    have okr := len.right.ok
    simp [Cell.right,Cell.mid] at okr
    rw [read,mass,il J.left len.left (by simp [Cell.left,Cell.mid]; omega),
        ir J.right len.right (by simp [Cell.right,Cell.mid]; omega)]
    cases d <;> cases u <;>
      simp [Cell.hit,Cell.test,Cell.left,Cell.right,Cell.mid] <;> split_ifs <;> omega
end Tree
end IntervalSums.Adaptive

namespace IntervalSums.Adaptive.Tree
variable {C h : ℕ} {t : Tree} {J : Cell}

def sumAt (t : Tree) (J : Cell) (u : Bool) (z : ℕ) :=
  t.read J true u z + t.read J false u z

theorem outside_eq (g : Good C h t) (fit : J.Fits h) {z : ℕ}
    (out : z < J.a ∨ J.b < z) : t.sumAt J true z = t.sumAt J false z := by
  unfold sumAt
  have := fit.ok
  simp only [outside g J _ _ z fit out]
  simp [Cell.hit,Cell.test]; split_ifs <;> omega

/-- Only one child at a time can spend any of the uncertainty budget. -/
theorem width (g : Good C h t) (fit : J.Fits h) (z : ℕ) :
    t.sumAt J true z ≤ t.sumAt J false z + C*h := by
  induction g generalizing J with
  | nil => simp [sumAt,read]
  | leaf =>
    have e : J.b = J.a := by simp [Cell.Fits] at fit; omega
    simp [sumAt,read,Cell.hit,Cell.test,e]
  | @branch p s l r h cap _ gl gr il ir =>
    have step : l.sumAt J.left true z + r.sumAt J.right true z ≤
        l.sumAt J.left false z + r.sumAt J.right false z + C*h := by
      by_cases hz : z ≤ J.mid
      · rw [outside_eq gr fit.right (Or.inl (show z < J.mid+1 by omega))]
        have := il fit.left; omega
      · rw [outside_eq gl fit.left (Or.inr (show J.mid < z by omega))]
        have := ir fit.right; omega
    have ep : J.hit true true z p ≤ p := by unfold Cell.hit; split <;> omega
    have es : J.hit false true z s ≤ s := by unfold Cell.hit; split <;> omega
    simp only [sumAt,read,if_true,Bool.false_eq_true,if_false,Nat.mul_succ] at *
    omega

/-- Even unary paths have a full parent for every nonroot node. -/
theorem nodes_le (g : Good C h t) :
    C * t.nodes ≤ C + 2*(t.mass true + t.mass false) := by
  induction g with
  | nil => simp [nodes]
  | leaf => simp [mass,nodes]
  | @branch p s l r h kc full _ _ il ir =>
    by_cases hc : p+s < C
    · obtain ⟨rfl,rfl⟩ := full hc
      simp [mass,nodes]
    simp [mass,nodes,Nat.mul_add]; omega

end IntervalSums.Adaptive.Tree
