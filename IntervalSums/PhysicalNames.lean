/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.BandEncoding
public import IntervalSums.CellPaths
public import IntervalSums.LeafBlocks

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Cell names determined by the two-root header

A path leads from the union of the two roots to a coarse leaf. If
that leaf can be refined, its name gives the full index interval.
Otherwise a separate singleton name is used for each mark in it.
-/
namespace IntervalSums.Comparison.Pivot.Band
open Classical Finset Anchor Subdivision
noncomputable section

structure LeafName (m D f : ℕ) where
  path : List Bool
  first : ℕ
  n : ℕ
  fine : Bool
  depth : path.length ≤ f+1
  pos : 0 < n
  bound : first + n ≤ m+1
  small : fine = true → n ≤ D^4
  single : fine = false → n = 1

namespace LeafName
variable {m D f : ℕ}

instance : Inhabited (LeafName m D f) :=
  ⟨⟨[],0,1,false,by simp,by decide,by omega,by simp,by simp⟩⟩

theorem ext {u v : LeafName m D f} (h : u.path = v.path) (h' : u.fine = v.fine)
    (ho : u.first = v.first) (hn : u.n = v.n) : u = v := by
  cases u
  cases v
  simp_all

instance : Finite (LeafName m D f) := by
  let code (u : LeafName m D f) :
      (Σ j : Fin (f+2), List.Vector Bool j.val) × Bool × Fin (m+2) × Fin (m+2) :=
    (⟨⟨u.path.length,Nat.lt_succ_of_le u.depth⟩,⟨u.path,rfl⟩⟩,u.fine,
      ⟨u.first,by have := u.bound; omega⟩,⟨u.n,by have := u.bound; omega⟩)
  apply Finite.of_injective code
  intro u v he
  exact ext (congrArg (fun w => w.1.2.val) he) (congrArg (fun w => w.2.1) he)
    (congrArg (fun w => w.2.2.1.val) he) (congrArg (fun w => w.2.2.2.val) he)

instance : Fintype (LeafName m D f) := Fintype.ofFinite _

def bits (d : ℕ) (u : LeafName m D f) :=
  if u.fine then min (f+1 - u.path.length) d else 0

def cells (m D f d : ℕ) (c : Anchor.Cell) : Cells (LeafName m D f) m d where
  first := first
  n := n
  V u := position (follow c u.path) (u.bits d) d
  pos := pos
  end_le := bound
  mono _ := position_mono _ _ _

def naming (m D f d : ℕ) (c : Anchor.Cell) : (cells m D f d c).Naming D where
  path := path
  refined := fine
  small := small
  single := single
  identify _ _ := ext

variable (m D f : ℕ) (p : ℕ → List Bool) (hc : Consecutive m p)
    (hd : ∀ i < m, (p i).length ≤ f+1)

def fineAt (i : ℕ) : Prop := (block m p i).card ≤ D^4 ∧ (p i).length < f+1

def label (i : ℕ) (hi : i < m) : LeafName m D f :=
  if h : fineAt m D f p i then
    ⟨p i,firstIn m p i,(block m p i).card,true,hd i hi,block_pos p hi,
      (block_end p hc hi).trans (Nat.le_succ _),fun _ => h.1,by simp⟩
  else ⟨p i,i,1,false,hd i hi,by decide,by omega,by simp,by simp⟩

theorem path_label (i : ℕ) (hi : i < m) :
    (label m D f p hc hd i hi).path = p i := by
  unfold label
  split <;> rfl

theorem bits_label (d i : ℕ) (hi : i < m) :
    (label m D f p hc hd i hi).bits d =
      levels D d (f+1 - (p i).length) (block m p i) := by
  unfold label bits fineAt levels
  split_ifs <;> simp_all

theorem label_range (i : ℕ) (hi : i < m) :
    let u := label m D f p hc hd i hi
    firstIn m p i ≤ u.first ∧ u.first ≤ i ∧ i < u.first + u.n ∧
      u.first + u.n ≤ firstIn m p i + (block m p i).card ∧ u.first + u.n ≤ m := by
  have hh := block_contains p hc hi
  have he := block_end p hc hi
  unfold label
  split <;> dsimp <;> omega

theorem label_order (c : Anchor.Cell) (d : ℕ)
    (ord : ∀ i j, i ≤ j → p i ≠ p j →
      (follow c (p i)).lo + (follow c (p i)).width ≤ (follow c (p j)).lo)
    {i j : ℕ} (hij : i < j) (hj : j < m) :
    let G := cells m D f d c
    let u := label m D f p hc hd i (hij.trans hj)
    let v := label m D f p hc hd j hj
    u = v ∨ G.precedes u v := by
  intro G u v
  by_cases he : p i = p j
  · have hs := block_same m p he
    have hh : fineAt m D f p i ↔ fineAt m D f p j := by simp only [fineAt,he,hs.1]
    by_cases hr : fineAt m D f p i
    · left
      apply ext <;> simp only [u,v,label,dif_pos hr,dif_pos (hh.mp hr),he,hs.1,hs.2]
    right
    have hr' := mt hh.mpr hr
    simp only [Cells.precedes,G,cells,u,v,label,dif_neg hr,dif_neg hr',bits,Bool.false_eq_true,
      if_false,position_zero,he,le_refl,implies_true,and_true]
    exact hij
  right
  refine ⟨?_,?_⟩
  · exact (label_range m D f p hc hd i (hij.trans hj)).2.2.2.1.trans
      ((block_before p hc hij hj he).trans (label_range m D f p hc hd j hj).1)
  intro y z
  have hu : u.path = p i := path_label ..
  have hv : v.path = p j := path_label ..
  exact (position_bounds (follow c u.path) (u.bits d) d y).2.trans
    ((show (follow c u.path).lo + (follow c u.path).width ≤ (follow c v.path).lo by
      rw [hu,hv]; exact ord i j hij.le he).trans (position_bounds _ _ _ z).1)

end LeafName
end
end IntervalSums.Comparison.Pivot.Band
