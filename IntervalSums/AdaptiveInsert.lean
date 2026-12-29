/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AdaptiveTrim

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-! # A binary multiplicity as one update
The tree operation does not construct an expanded list. The list of
individual cells in its specification is a proof witness only. -/
namespace IntervalSums.Adaptive

def hits (d u : Bool) (z : ℕ) (xs : List Cell) :=
  (xs.map (fun I => I.hit d u z 1)).sum

@[simp] theorem hits_nil (d u : Bool) (z : ℕ) : hits d u z [] = 0 := rfl
@[simp] theorem hits_cons (d u : Bool) (z : ℕ) (J : Cell) (xs : List Cell) :
    hits d u z (J :: xs) = J.hit d u z 1 + hits d u z xs := by simp [hits]
@[simp] theorem hits_append (d u : Bool) (z : ℕ) (xs ys : List Cell) :
    hits d u z (xs ++ ys) = hits d u z xs + hits d u z ys := by simp [hits]
@[simp] theorem hits_rep (d u : Bool) (z k : ℕ) (J : Cell) :
    hits d u z (List.replicate k J) = J.hit d u z k := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, hits_cons, ih, Cell.hit_add]; omega

namespace Tree
def atRoot : Tree → Bool → ℕ
  | nil, _ => 0
  | node p s _ _, d => if d then p else s
def lower : Tree → Tree
  | nil => nil
  | node _ _ l _ => l
def upper : Tree → Tree
  | nil => nil
  | node _ _ _ r => r

def room (C : ℕ) (t : Tree) := C - (t.atRoot true + t.atRoot false)

def grow (t : Tree) (d : Bool) (k : ℕ) (l r : Tree) :=
  node (t.atRoot true + if d then k else 0)
    (t.atRoot false + if d then 0 else k) l r

def push (C : ℕ) (d : Bool) (x : ℕ) : ℕ → Tree → Cell → ℕ → Tree
  | 0, t, _, k => t.grow d k .nil .nil
  | h+1, t, J, k =>
    if k ≤ room C t then t.grow d k t.lower t.upper
    else if x ≤ J.mid then t.grow d (room C t)
      (push C d x h t.lower J.left (k - room C t)) t.upper
    else t.grow d (room C t) t.lower
      (push C d x h t.upper J.right (k - room C t))

variable {C h x : ℕ} {t : Tree} {J : Cell}

theorem mass_unfold (t : Tree) (d : Bool) :
    t.mass d = t.atRoot d + t.lower.mass d + t.upper.mass d := by cases t <;> rfl
theorem read_unfold (t : Tree) (J : Cell) (d u : Bool) (z : ℕ) :
    t.read J d u z =
      J.hit d u z (t.atRoot d) + t.lower.read J.left d u z + t.upper.read J.right d u z := by
  cases t <;> simp [read,atRoot,lower,upper]

theorem grow_mass (t l r : Tree) (d e : Bool) (k : ℕ) :
    (t.grow d k l r).mass e = t.atRoot e + (if e=d then k else 0) + l.mass e + r.mass e := by
  cases d <;> cases e <;> simp [grow,mass]

theorem grow_read (t l r : Tree) (J : Cell) (d e u : Bool) (k z : ℕ) :
    (t.grow d k l r).read J e u z =
    J.hit e u z (t.atRoot e) + (if e=d then J.hit d u z k else 0)
     + l.read J.left e u z + r.read J.right e u z := by
  cases d <;> cases e <;> simp [grow,read,Cell.hit_add]

theorem Good.parts (g : Good C (h+1) t) :
    t.atRoot true + t.atRoot false ≤ C ∧
    (t.atRoot true + t.atRoot false < C → t.lower = Tree.nil ∧ t.upper = Tree.nil) ∧
    Good C h t.lower ∧ Good C h t.upper := by
  cases g with
  | nil => exact ⟨Nat.zero_le _,fun _ => ⟨rfl,rfl⟩,.nil _,.nil _⟩
  | branch cap full hl hr => exact ⟨cap,full,hl,hr⟩

theorem grow_full (g : Good C (h+1) t) {l r : Tree} (gl : Good C h l) (gr : Good C h r)
    (d : Bool) : Good C (h+1) (t.grow d (room C t) l r) := by
  have := g.parts.1
  unfold grow room
  exact .branch (by split_ifs <;> omega) (by intro h; split_ifs at h <;> omega) gl gr

theorem push_good (g : Good C h t) (J : Cell) (d : Bool) (x k : ℕ) :
    Good C h (push C d x h t J k) := by
  induction h generalizing J t k with
  | zero => exact .leaf _ _
  | succ h ih =>
    obtain ⟨cap,full,gl,gr⟩ := g.parts
    rw [push]; split
    next hk =>
      unfold room at hk
      exact .branch (by split_ifs <;> omega)
        (fun e => full (by split_ifs at e <;> omega)) gl gr
    split
    · exact grow_full g (ih gl _ _) gr d
    · exact grow_full g gl (ih gr _ _) d

theorem push_mass (g : Good C h t) (J : Cell) (d e : Bool) (x k : ℕ) :
    (push C d x h t J k).mass e = t.mass e + if e=d then k else 0 := by
  induction h generalizing J t k with
  | zero =>
    rw [push,grow_mass,mass_unfold t]
    cases g <;> simp [lower,upper,mass]
  | succ h ih =>
    obtain ⟨_,_,gl,gr⟩ := g.parts
    rw [push,mass_unfold t]; split
    · rw [grow_mass]; omega
    split
    · rw [grow_mass,ih gl]; split_ifs <;> omega
    · rw [grow_mass,ih gr]; split_ifs <;> omega

/-- Each unit has one fixed endpoint cell, shared across every query,
both modes of rounding, and every future restriction. -/
theorem push_reads (g : Good C h t) (fit : J.Fits h) (hx : J.Has x) (d : Bool) (k : ℕ) :
    ∃ xs : List Cell, xs.length = k ∧ (∀ I ∈ xs, I.Has x) ∧
    ∀ e u z, (push C d x h t J k).read J e u z =
      t.read J e u z + if e=d then hits d u z xs else 0 := by
  induction h generalizing t J k with
  | zero =>
    refine ⟨List.replicate k J,by simp,fun I hi => ?_,fun e u z => ?_⟩
    · have hI := (List.mem_replicate.mp hi).2
      exact hI.symm ▸ hx
    rw [push,grow_read,read_unfold t,hits_rep]
    cases g <;> simp [lower,upper,read]
  | succ h ih =>
    obtain ⟨_,_,gl,gr⟩ := g.parts
    rw [push]; split
    · refine ⟨List.replicate k J,by simp,fun I hi => ?_,fun e u z => ?_⟩
      · exact (List.mem_replicate.mp hi).2.symm ▸ hx
      rw [grow_read,read_unfold t,hits_rep]; omega
    next hk =>
      have add {xs : List Cell} (len : xs.length = k - room C t) (valid : ∀ I ∈ xs, I.Has x) :
          (List.replicate (room C t) J ++ xs).length = k ∧
            ∀ I ∈ List.replicate (room C t) J ++ xs, I.Has x := by
        constructor
        · rw [List.length_append,List.length_replicate,len]; omega
        · intro I hi
          rcases List.mem_append.mp hi with a|b
          · exact (List.mem_replicate.mp a).2.symm ▸ hx
          · exact valid I b
      split
      next a =>
        obtain ⟨xs,len,val,r⟩ := ih gl fit.left ⟨hx.1,a⟩ (k - room C t)
        refine ⟨_,(add len val).1,(add len val).2,fun e u z => ?_⟩
        rw [grow_read,read_unfold t,r,hits_append,hits_rep]
        split_ifs <;> omega
      next a =>
        obtain ⟨xs,len,val,r⟩ := ih gr fit.right ⟨Nat.lt_of_not_ge a,hx.2⟩ (k - room C t)
        refine ⟨_,(add len val).1,(add len val).2,fun e u z => ?_⟩
        rw [grow_read,read_unfold t,r,hits_append,hits_rep]
        split_ifs <;> omega

end Tree
end IntervalSums.Adaptive
