/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AdaptiveScaleCheck
public import IntervalSums.AdaptiveCode

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Passing a two-sided endpoint tree to a new scale

The first position of a child is b. A forward local index i represents
b+i. In reverse order i represents b+(m-1-i). The weighted lengths can
exceed m, since the scale operation clips them before building its grid.
-/
namespace IntervalSums.AdaptiveScale
open Adaptive

variable {m C h : ℕ} {v : View} {J K : Cell} {f : Load} {b : ℕ}

/-- The interface from Theorem 12 to Corollary 13. The exact counts
enter only the correctness proof of a scale change. -/
def ofView (g : v.Valid C h) (e : J.Fits h) (tr : v.Tracks J K f)
    (dom : ∀ i : Fin m, K.Has (b+i.val)) : Reports m (C*h) where
  left i := v.read J true true (b+i.val)
  right i := v.read J false true (b+i.val)
  actual i := f true (b+i.val) + f false (b+i.val)
  decreasing := fun _ _ he => (v.read_mono J true (Nat.add_le_add_left he b)).1
  increasing := fun _ _ he => (v.read_mono J true (Nat.add_le_add_left he b)).2
  lower i := (View.guarantee g e tr (dom i)).1
  upper i := (View.guarantee g e tr (dom i)).2

namespace Carry

def span (d : Bool) (b m : ℕ) (I : Cell) :=
  if d then I.b+1-b else b+m-I.a

def row (d : Bool) (b m : ℕ) (I : Cell) (p q : ℕ) :=
  (span d b m I,if d then p else q)

def pieces (d : Bool) (b m : ℕ) : Tree → Cell → List (ℕ × ℕ)
  | .nil, _ => []
  | .node p q l r, I =>
    row d b m I p q :: (pieces d b m l I.left ++ pieces d b m r I.right)

def counts (d : Bool) (b m : ℕ) (v : View) (J : Cell) :=
  (m,v.top d - v.tree.mass d) :: pieces d b m v.tree J

def position (d : Bool) (b : ℕ) (i : Fin m) :=
  if d then b+i.val else b+i.rev.val

theorem row_hit (d : Bool) (b : ℕ) (I : Cell) (p q : ℕ) (i : Fin m) :
    (if i.val < (row d b m I p q).1 then (row d b m I p q).2 else 0) =
    I.hit d true (position d b i) (if d then p else q) := by
  cases d <;> simp [row,span,Cell.hit,Cell.test,position,Fin.val_rev] <;> split_ifs <;> omega

theorem pieces_read (d : Bool) (b : ℕ) (t : Tree) (J : Cell) (i : Fin m) :
    mass (pieces d b m t J) i.val = t.read J d true (position d b i) := by
  induction t generalizing J with
  | nil => simp [pieces,mass,Tree.read]
  | node p q l r il ir =>
    rw [pieces,Tree.read,← il,← ir]
    simp only [mass,List.map_cons,List.map_append,List.sum_cons,List.sum_append,row_hit,add_assoc]

theorem counts_read (d : Bool) (b : ℕ) (v : View) (J : Cell) (i : Fin m) :
    mass (counts d b m v J) i.val = v.read J d true (position d b i) := by
  rw [counts,View.read,← pieces_read]
  simp only [mass,List.map_cons,List.sum_cons,if_pos i.isLt]

theorem counts_length (d : Bool) (b m : ℕ) (v : View) (J : Cell) :
    (counts d b m v J).length = v.tree.nodes + 1 := by
  suffices hs : ∀ t : Tree, ∀ I, (pieces d b m t I).length = t.nodes by
    rw [counts,List.length_cons,hs]
  intro t
  induction t with
  | nil => intro I; rfl
  | node p q l r il ir =>
    intro I
    rw [pieces,List.length_cons,List.length_append,il,ir,Tree.nodes]; omega

structure Data where
  base : ℕ
  root : Cell
  view : View
  minus : List (ℕ × ℚ)
  plus : List (ℕ × ℚ)

def Data.inc (z : Data) (m : ℕ) : Increment :=
  ⟨counts true z.base m z.view z.root, counts false z.base m z.view z.root, z.minus, z.plus⟩

/-- The extra contributions can also be given by forward and reversed
differences of arbitrary input profiles, via rows_rat. -/
theorem Data.agrees (z : Data) (g : z.view.Valid C h) (e : z.root.Fits h)
    (tr : z.view.Tracks z.root K f) (dom : ∀ i : Fin m, K.Has (z.base+i.val))
    (d : Extra ℚ m) (hm : ∀ i : Fin m, mass z.minus i.val = d.left i)
    (hp : ∀ i : Fin m, mass z.plus i.val = d.right i.rev) :
    (z.inc m).agrees (ofView g e tr dom) d :=
  ⟨counts_read true z.base z.view z.root, counts_read false z.base z.view z.root,hm,hp⟩

theorem dense (g : v.Valid C h) (e : J.Fits h)
    (tr : v.Tracks J K f) (dom : ∀ i : Fin m, K.Has (b+i.val))
    (d : Extra ℚ m) :
    ((Data.mk b J v (rowsOf d.left) (rowsOf (d.right ∘ Fin.rev))).inc m).agrees
      (ofView g e tr dom) d :=
  Data.agrees _ g e tr dom d (rows_rat _) (rows_rat _)

end Carry
end IntervalSums.AdaptiveScale
