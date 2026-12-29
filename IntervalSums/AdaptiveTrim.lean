/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AdaptiveTree

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # Restricting the four reports to a child
We keep the two inclusive upper counts at the extremes, rather than storing
the two constant offsets separately. Thus trimming needs no side list.
-/
namespace IntervalSums.Adaptive

def Cell.edge (J : Cell) (d : Bool) : ℕ := if d then J.a else J.b

namespace Tree
def trim (K : Cell) : Tree → Cell → Tree
  | nil, _ => nil
  | node p s l r, J =>
    if J.b < K.a ∨ K.b < J.a then nil
    else node p s (trim K l J.left) (trim K r J.right)

variable {C h : ℕ} {t : Tree} {J K : Cell}
theorem trim_good (g : Good C h t) (K J : Cell) : Good C h (trim K t J) := by
  induction g generalizing J with
  | nil => exact .nil _
  | leaf => simp only [trim]; split; exact .nil _; exact .leaf _ _
  | branch cap full _ _ il ir =>
    rw [trim]; split
    · exact .nil _
    · exact .branch cap (fun e => by simp [(full e).1,(full e).2,trim]) (il _) (ir _)

theorem trimmed (g : Good C h t) (fit : J.Fits h) (d u : Bool) {z : ℕ} (hz : K.Has z) :
    (trim K t J).mass d ≤ t.read J d true (K.edge d) ∧
    (trim K t J).mass d + t.read J d u z =
      t.read J d true (K.edge d) + (trim K t J).read J d u z := by
  have work {h : ℕ} {t : Tree} {J : Cell} (good : Good C h t) (f : J.Fits h)
      (out : J.b < K.a ∨ K.b < J.a) :
      t.read J d u z = t.read J d true (K.edge d) := by
    obtain ⟨_,_⟩ := hz
    have := f.ok
    rw [outside good J d u z f (by omega),
        outside good J d true (K.edge d) f (by unfold Cell.edge; split <;> omega)]
    cases d <;> cases u <;> simp [Cell.hit,Cell.edge,Cell.test] <;> split_ifs <;> omega
  have keep (J : Cell) (ov : ¬(J.b < K.a ∨ K.b < J.a)) (v : ℕ) :
      J.hit d true (K.edge d) v = v := by
    cases d <;> simp [Cell.hit,Cell.edge,Cell.test] <;> omega
  induction g generalizing J with
  | nil => simp [trim,mass,read]
  | leaf p s =>
    rw [trim]; split
    next out =>
      rw [work (.leaf p s) fit out]
      simp [mass,read]
    next ov => simp [trim,mass,read,keep J ov]
  | @branch p s l r h cap full gl gr il ir =>
    rw [trim]; split
    next out =>
      rw [work (.branch cap full gl gr) fit out]
      simp [mass,read]
    next ov =>
      have al := il fit.left
      have ar := ir fit.right
      simp only [mass,read,keep J ov]
      omega
end Tree

structure View where
  tree : Tree
  pre : ℕ
  suf : ℕ
deriving DecidableEq, Repr

namespace View
def zero : View := ⟨.nil,0,0⟩
def top (v : View) (d : Bool) := if d then v.pre else v.suf
def read (v : View) (J : Cell) (d u : Bool) (z : ℕ) :=
  v.top d - v.tree.mass d + v.tree.read J d u z
def Valid (C h : ℕ) (v : View) : Prop :=
  v.tree.Good C h ∧ ∀ d, v.tree.mass d ≤ v.top d
def cut (v : View) (J K : Cell) : View :=
  ⟨v.tree.trim K J,v.read J true true K.a,v.read J false true K.b⟩

variable {C h : ℕ} {v : View} {J K : Cell}

@[simp] theorem zero_read (J : Cell) (d u : Bool) (z : ℕ) : zero.read J d u z = 0 := by
  simp [read,zero,Tree.mass,Tree.read,top]
theorem zero_valid (C h : ℕ) : Valid C h zero := ⟨.nil _, fun _ => Nat.zero_le _⟩

theorem read_le (g : v.Valid C h) (J : Cell) (d u : Bool) (z : ℕ) :
    v.read J d u z ≤ v.top d := by
  have q := v.tree.read_le_mass J d u z
  have := g.2 d
  unfold read; omega

theorem read_mono (v : View) (J : Cell) (u : Bool) {x y : ℕ} (xy : x ≤ y) :
    v.read J true u y ≤ v.read J true u x ∧ v.read J false u x ≤ v.read J false u y :=
  ⟨Nat.add_le_add_left (v.tree.read_mono J u xy).1 _,
   Nat.add_le_add_left (v.tree.read_mono J u xy).2 _⟩

theorem width (g : v.Valid C h) (fit : J.Fits h) (z : ℕ) :
    v.read J true true z + v.read J false true z ≤
    v.read J true false z + v.read J false false z + C*h := by
  have t := Tree.width g.1 fit z
  unfold Tree.sumAt at t
  unfold read; omega

@[simp] theorem cut_top (v : View) (J K : Cell) (d : Bool) :
    (v.cut J K).top d = v.read J d true (K.edge d) := by cases d <;> rfl

theorem cut_valid (g : v.Valid C h) (fit : J.Fits h) (ok : K.a ≤ K.b) :
    (v.cut J K).Valid C h := by
  refine ⟨Tree.trim_good g.1 K J, fun d => ?_⟩
  have t := (Tree.trimmed g.1 fit d true (show K.Has K.a from ⟨le_rfl, ok⟩)).1
  rw [cut_top]
  exact t.trans (Nat.le_add_left _ _)

/-- Trimming never moves a previously recorded endpoint. -/
theorem cut_read (g : v.Valid C h) (fit : J.Fits h) {z : ℕ} (hz : K.Has z) (d u : Bool) :
    (v.cut J K).read J d u z = v.read J d u z := by
  have t := Tree.trimmed g.1 fit d u hz
  simp only [read,cut_top,show (v.cut J K).tree = v.tree.trim K J from rfl]
  omega

end View
end IntervalSums.Adaptive
