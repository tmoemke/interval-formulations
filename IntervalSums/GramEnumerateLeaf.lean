/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramRationalGate

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Recovering and comparing physical descriptor letters

A refined name stores the two endpoint offsets from its mark.
Unrefined names are singletons. To check disjoint physical ranges
only the least and greatest comparison numbers need to be tested.
-/
namespace IntervalSums.Anchor.Subdivision.Slice.Rational.Record
open Finset Comparison.Pivot.Band
variable {n D f : ℕ}

deriving instance DecidableEq for LeafName

def leaf (n D f : ℕ) (p : List Bool) (k t : ℕ) (refined : Bool) : LeafName n D f :=
  if h : p.length ≤ f+1 ∧ 0 < t ∧ k+t ≤ n+1 ∧
      (refined = true → t ≤ D^4) ∧ (refined = false → t = 1) then
    ⟨p,k,t,refined,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩
  else ⟨[],0,1,false,by simp,by decide,by omega,by simp,by simp⟩

theorem leaf_eq (u : LeafName n D f) :
    leaf n D f u.path u.first u.n u.fine = u := by
  rw [leaf,dif_pos ⟨u.depth,u.pos,u.bound,u.small,u.single⟩]

def unpack (n D f i : ℕ) (p : List Bool) : Offset D → LeafName n D f
  | none => leaf n D f p i 1 false
  | some (l,r) => leaf n D f p (i-l.val) (l.val+1+r.val) true

def offsets (i : ℕ) (u : LeafName n D f) : Offset D :=
  if h : u.fine = true ∧ u.first ≤ i ∧ i < u.first + u.n then
    have := u.small h.1
    some (⟨i-u.first,by omega⟩,⟨u.first+u.n-1-i,by omega⟩)
  else none

theorem unpack_eq {i : ℕ} (u : LeafName n D f) (hi : u.first ≤ i ∧ i < u.first + u.n) :
    unpack n D f i u.path (offsets i u) = u := by
  cases h : u.fine with
  | false =>
    rw [offsets,dif_neg (fun e => Bool.false_ne_true (h.symm.trans e.1)),unpack]
    have hn := u.single h
    simpa only [h,hn,show u.first = i by omega] using leaf_eq u
  | true =>
    rw [offsets,dif_pos ⟨h,hi⟩,unpack]
    dsimp only
    rw [show i - (i-u.first) = u.first by omega,
      show i-u.first+1+(u.first+u.n-1-i) = u.n by omega,← h,leaf_eq]

def value (d : ℕ) (c : Cell) (v : LeafName n D f) (x : Comparison.Number d) : ℚ :=
  let cell := follow c v.path
  let k := v.bits d
  cell.lo + (min x.val (2^k-1) : ℕ) * (cell.width / 2^k)

theorem value_eq (d : ℕ) (c : Cell) (v : LeafName n D f) (x : Comparison.Number d) :
    (value d c v x : ℝ) = (LeafName.cells n D f d c.real).V v x := by
  change _ = position (Subdivision.follow c.real v.path) (v.bits d) d x
  rw [← follow_eq]
  simp only [position,value,Cell.real]
  push_cast
  rfl

def top (d : ℕ) : Comparison.Number d :=
  ⟨2^d-1,by have := Nat.two_pow_pos d; omega⟩

def bottom (d : ℕ) : Comparison.Number d := ⟨0,Nat.two_pow_pos d⟩

def before (d : ℕ) (c : Cell) (v w : LeafName n D f) : Prop :=
  v.first + v.n ≤ w.first ∧ value d c v (top d) ≤ value d c w (bottom d)

theorem before_eq (d : ℕ) (c : Cell) (v w : LeafName n D f) :
    before d c v w ↔ (LeafName.cells n D f d c.real).precedes v w := by
  let G := LeafName.cells n D f d c.real
  rw [before,← Rat.cast_le (K:=ℝ),value_eq,value_eq,Cells.precedes]
  apply and_congr_right
  intro _
  constructor
  · intro h x y
    have hu : x ≤ top d := Fin.mk_le_mk.mpr (by have := x.isLt; omega)
    have hl : bottom d ≤ y := Nat.zero_le _
    exact (G.mono v hu).trans (h.trans (G.mono w hl))
  exact fun h => h _ _

def compatible (d : ℕ) (c : Cell) (v w : LeafName n D f) :=
  v = w ∨ before d c v w ∨ before d c w v

instance (d : ℕ) (c : Cell) (v w : LeafName n D f) : Decidable (compatible d c v w) := by
  unfold compatible before
  infer_instance

theorem compatible_eq (d : ℕ) (c : Cell) (v w : LeafName n D f) :
    compatible d c v w ↔ (LeafName.cells n D f d c.real).compatible v w := by
  simp only [compatible,Cells.compatible,before_eq]

end IntervalSums.Anchor.Subdivision.Slice.Rational.Record
