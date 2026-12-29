/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.RankArms
public import IntervalSums.BlockOrigin

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Local references for one complete crossing

At a fixed height the two occupied neighbors have a shared physical
boundary. Each tuple below their meeting recovers the boundary from
one of its own endpoints. At the meeting the two children recover
the same boundary. A copy at either end can therefore use the local
reference even if it is reading the other block.
-/
namespace IntervalSums.Upper.NamedKey.ExpandedPositions
open Classical
noncomputable section

variable {n H m P : ℕ} {X : RankData n H} {k : Fin (Full.cap m)}

/-- Direct the comparison from either one of two neighboring blocks. -/
structure Crossing (X : RankData n H) (k : Fin (Full.cap m)) where
  height : ℕ
  left : ℕ
  fromRight : Bool
  occupied : left ∈ X.occupied height
  next : left+1 ∈ X.occupied height
  joined : left/2^k.val = (left+1)/2^k.val
  separate : ∀ t, t < k.val → left/2^t ≠ (left+1)/2^t

namespace Crossing
variable (c : Crossing X k)

def ofMeeting {h i d : ℕ} (a : i ∈ X.occupied h) (b : i+1 ∈ X.occupied h)
    (hj : Shift.Joined i i (i+1) d) (hk : k.val = Shift.meeting i i (i+1) d)
    (fromRight : Bool) : Crossing X k where
  height := h
  left := i
  fromRight := fromRight
  occupied := a
  next := b
  joined := by rw [hk]; exact (Shift.meeting_spec hj).2.1.2
  separate t ht he := (Shift.meeting_spec hj).2.2 t (ht.trans_eq hk) ⟨rfl,he⟩

def L := X.block c.height c.left
def R := X.block c.height (c.left+1)

def side (right : Bool) (t : ℕ) :=
  X.block (c.height+t) (if right then (c.left+1)/2^t else c.left/2^t)

def ref (right : Bool) (t : ℕ) :=
  if right then (c.side right t).lo else (c.side right t).hi+1

theorem boundary (right : Bool) {t : ℕ} (ht : t < k.val) :
    c.ref right t = c.L.hi+1 ∧ c.ref right t = c.R.lo := by
  obtain ⟨hl,hr⟩ := X.extreme c.occupied c.next (c.separate t ht)
  have he := X.touch c.occupied c.next
  cases right <;> simp [ref,side,L,R,hl,hr,he]

include c in
theorem positive : 0 < k.val := by
  by_contra! h
  have he := c.joined
  simp [Nat.eq_zero_of_le_zero h] at he

theorem split :
    (c.side false (k.val-1)).hi + 1 = (c.side true (k.val-1)).lo :=
  (c.boundary false (Nat.sub_lt c.positive (by decide : 0 < 1))).1.trans
    (c.boundary true (Nat.sub_lt c.positive (by decide : 0 < 1))).1.symm

def atCut {t : ℕ} (inside : (c.L.lo ≤ t ∧ t ≤ c.L.hi+1) ∨ (c.R.lo ≤ t ∧ t ≤ c.R.hi+1))
    (tag : Fin (4 * Full.cap m + 1)) (direction : Fin 4) : Touching n k t where
  height := tag
  orientation := direction
  source := if c.fromRight then c.R else c.L
  target := if c.fromRight then c.L else c.R
  source_bound := by split <;> apply X.block_hi
  target_bound := by split <;> apply X.block_hi
  touch := by
    have he : c.L.hi+1 = c.R.lo := X.touch c.occupied c.next
    cases c.fromRight <;> simp [he]
  inside := by cases c.fromRight <;> simp only [if_true,Bool.false_eq_true,if_false] <;> tauto

def along (right : Bool) {t : ℕ} (ht : t < k.val)
    (tag : Fin (4 * Full.cap m + 1)) (direction : Fin 4) :
    Touching n k (c.ref right t) :=
  c.atCut (Or.inl (by rw [(c.boundary right ht).1]; exact
    ⟨c.L.nonempty.trans (Nat.le_succ _),le_rfl⟩)) tag direction

theorem canonical_along (T : ℕ → ℝ) (ht : Anchor.Separated T) (hz : 0 ≤ T 0)
    (seed : PhysicalSeeds m P) (right : Bool) {t : ℕ} (he : t < k.val)
    (tag : Fin (4 * Full.cap m + 1)) (direction : Fin 4)
    {v : ℕ} (inside : (c.L.lo ≤ v ∧ v ≤ c.L.hi+1) ∨ (c.R.lo ≤ v ∧ v ≤ c.R.hi+1))
    (tag' : Fin (4 * Full.cap m + 1)) (direction' : Fin 4) :
    (c.along right he tag direction).origin T ht hz seed =
      (c.atCut inside tag' direction').origin T ht hz seed := rfl

end Crossing
end
end IntervalSums.Upper.NamedKey.ExpandedPositions
