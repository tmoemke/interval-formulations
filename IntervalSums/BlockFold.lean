/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.Blocks
public import IntervalSums.TreeRanks

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Canonical subtrees of a valid rank tree

A subtree carries its height, dyadic index and half-open physical interval.
The latter is exactly the fibre of the former two. Empty intervals are
allowed in the semantic invariant, including empty non-gap subtrees.
The descent procedure follows the most significant remaining bit of the
target block index.
-/

namespace IntervalSums

namespace Marks.Tree

/-- Descend from height h to the block of height e and absolute index i.
The value for a missing block is immaterial. -/
def descend : Tree → ℕ → ℕ → ℕ → Tree
  | .gap, _, _, _ => .gap
  | .leaf, h, e, _ => if h ≤ e then .leaf else .gap
  | .node s L R, h, e, i =>
    if h ≤ e then .node s L R else
    if i / 2^(h-1-e) % 2 = 0 then descend L (h-1) e i else descend R (h-1) e i

@[simp] theorem descend_self (T : Tree) (h i : ℕ) : T.descend h h i = T := by
  cases T <;> simp [descend]

theorem descend_step {h e : ℕ} (he : e ≤ h) (s i : ℕ) (L R : Tree) :
    (node s L R).descend (h+1) e i =
      if i / 2^(h-e) % 2 = 0 then L.descend h e i else R.descend h e i := by
  rw [descend, if_neg (by omega : ¬ h+1 ≤ e)]
  rfl

end Marks.Tree

namespace RankData
open Marks Finset

variable {n H h j l u e i : ℕ} {X : RankData n H} {T : Tree}

/-- Extend the finite rank vector to use the natural-number validity API. -/
def rankFn (X : RankData n H) (t : ℕ) := if ht : t < n+1 then X.r ⟨t, ht⟩ else 0

@[simp] theorem rankFn_at (X : RankData n H) (t : Fin (n+1)) :
    X.rankFn t.val = X.r t := by rw [rankFn, dif_pos t.isLt]

structure Canonical (X : RankData n H) (T : Tree) (h j l u : ℕ) : Prop where
  valid : Tree.Valid X.rankFn T h l u (j * 2^h)
  upper : u ≤ n+1
  fibre : ∀ t : Fin (n+1), X.index h t = j ↔ l ≤ t.val ∧ t.val < u

theorem root_index (X : RankData n H) (t : Fin (n+1)) : X.index (H+1) t = 0 :=
  Nat.div_eq_of_lt (X.bound t)

theorem canonical_root (X : RankData n H) {r : ℕ → ℕ}
    (hv : Tree.Valid r T (H+1) 0 (n+1) 0) (hr : ∀ t : Fin (n+1), r t.val = X.r t) :
    X.Canonical T (H+1) 0 0 (n+1) := by
  refine ⟨?_, le_rfl, fun t => iff_of_true (X.root_index t) ⟨Nat.zero_le _, t.isLt⟩⟩
  rw [Nat.zero_mul]
  apply hv.congr
  intro t _ ht
  exact (hr ⟨t,ht⟩).trans (X.rankFn_at ⟨t,ht⟩).symm

theorem ancestor_step (he : e ≤ h) (i : ℕ) :
    i / 2^(h+1-e) = i / 2^(h-e) / 2 := by
  rw [show h+1-e = h-e+1 by omega, pow_succ, Nat.div_div_eq_div_mul]

theorem under_index (X : RankData n H) {T : Tree} {a b k : ℕ}
    (hv : Tree.Valid X.rankFn T h a b (k*2^h)) (t : Fin (n+1))
    (ht : a ≤ t.val ∧ t.val < b) : X.index h t = k := by
  have hh := hv.bounds.2 t.val ht.1 ht.2
  rw [rankFn_at] at hh
  exact Nat.div_eq_of_lt_le hh.1 (by rw [Nat.succ_mul]; exact hh.2)

namespace Canonical

theorem children {s : ℕ} {L R : Tree}
    (hc : X.Canonical (.node s L R) (h+1) j l u) :
    X.Canonical L h (2*j) l s ∧ X.Canonical R h (2*j+1) s u := by
  have hv := hc.valid
  rw [Tree.Valid] at hv
  obtain ⟨hl,hu,hL,hR⟩ := hv
  have ha : j * 2^(h+1) = 2*j * 2^h := by rw [pow_succ]; ring
  rw [ha] at hL hR
  rw [← Nat.succ_mul] at hR
  have hll (t : Fin (n+1)) (ht : l ≤ t.val ∧ t.val < s) := X.under_index hL t ht
  have hrr (t : Fin (n+1)) (ht : s ≤ t.val ∧ t.val < u) := X.under_index hR t ht
  have hp (t : Fin (n+1)) : X.index h t / 2 = j ↔ l ≤ t.val ∧ t.val < u := by
    simpa only [X.index_add, pow_one] using hc.fibre t
  constructor
  · refine ⟨hL, hu.trans hc.upper, fun t => ⟨fun ht => ?_, hll t⟩⟩
    have hh := (hp t).mp (by omega)
    exact ⟨hh.1, lt_of_not_ge fun h' => by have := hrr t ⟨h', hh.2⟩; omega⟩
  · refine ⟨hR, hc.upper, fun t => ⟨fun ht => ?_, hrr t⟩⟩
    have hh := (hp t).mp (by omega)
    exact ⟨le_of_not_gt fun h' => by have := hll t ⟨hh.1,h'⟩; omega, hh.2⟩

theorem occupied (hc : X.Canonical T h j l u) : j ∈ X.occupied h ↔ l < u := by
  constructor
  · intro hj
    obtain ⟨t, _, ht⟩ := mem_image.mp hj
    exact ((hc.fibre t).mp ht).1.trans_lt ((hc.fibre t).mp ht).2
  · intro hl
    let t : Fin (n+1) := ⟨l, hl.trans_le hc.upper⟩
    exact mem_image.mpr ⟨t, mem_univ _, (hc.fibre t).mpr ⟨le_rfl, hl⟩⟩

theorem endpoints (hc : X.Canonical T h j l u) (hj : j ∈ X.occupied h) :
    (X.block h j).lo = l ∧ (X.block h j).hi+1 = u := by
  let B := X.block h j
  have he (t : Fin (n+1)) : B.lo ≤ t.val ∧ t.val ≤ B.hi ↔ l ≤ t.val ∧ t.val < u :=
    (X.mem_block hj t).trans (hc.fibre t)
  have hlo : l < u := hc.occupied.mp hj
  have hhi : B.hi ≤ n := X.block_hi _ _
  have hb : B.lo ≤ B.hi := B.nonempty
  have hu := hc.upper
  have h₁ := (he ⟨B.lo, by omega⟩).mp ⟨le_rfl, hb⟩
  have h₂ := (he ⟨B.hi, by omega⟩).mp ⟨hb, le_rfl⟩
  have h₃ := (he ⟨l, by omega⟩).mpr ⟨le_rfl, hlo⟩
  have h₄ := (he ⟨u-1, by omega⟩).mpr ⟨by dsimp; omega, by dsimp; omega⟩
  change B.lo = l ∧ B.hi+1 = u
  dsimp only at h₁ h₂ h₃ h₄
  omega

theorem block_valid (hc : X.Canonical T h j l u) (hj : j ∈ X.occupied h) :
    Tree.Valid (X.block h j).rank T h (X.block h j).lo ((X.block h j).hi+1)
      (X.block h j).origin := by
  obtain ⟨hl,hu⟩ := hc.endpoints hj
  rw [hl, hu, X.block_origin]
  apply hc.valid.congr
  intro t _ ht
  let a : Fin (n+1) := ⟨t, ht.trans_le hc.upper⟩
  exact (X.rankFn_at a).trans (X.block_rank hj a).symm

theorem descendant (hc : X.Canonical T h j l u) (he : e ≤ h)
    (hi : i ∈ X.occupied e) (ha : i / 2^(h-e) = j) :
    X.Canonical (T.descend h e i) e i (X.block e i).lo ((X.block e i).hi+1) := by
  induction h generalizing T j l u with
  | zero =>
    have : e = 0 := by omega
    subst e
    simp only [Nat.sub_self, pow_zero, Nat.div_one] at ha
    subst j
    rw [Tree.descend_self, (hc.endpoints hi).1, (hc.endpoints hi).2]
    exact hc
  | succ h ih =>
    rcases he.eq_or_lt with rfl | he'
    · simp only [Nat.sub_self, pow_zero, Nat.div_one] at ha
      subst j
      rw [Tree.descend_self, (hc.endpoints hi).1, (hc.endpoints hi).2]
      exact hc
    · have hp := X.ancestor_mem hi (h+1-e)
      rw [Nat.add_sub_of_le he, ha] at hp
      have hlu := hc.occupied.mp hp
      have hv := hc.valid
      cases T with
      | gap => rw [Tree.Valid] at hv; omega
      | leaf => simp [Tree.Valid] at hv
      | node s L R =>
        have heh : e ≤ h := by omega
        rw [Tree.descend_step heh]
        rw [ancestor_step heh] at ha
        split
        · exact ih hc.children.1 heh (by omega)
        · exact ih hc.children.2 heh (by omega)

end Canonical

theorem to_root (X : RankData n H) (he : e ≤ H+1) (hi : i ∈ X.occupied e) :
    i / 2^(H+1-e) = 0 := by
  obtain ⟨t, _, rfl⟩ := mem_image.mp hi
  rw [← X.index_add, Nat.add_sub_of_le he, root_index]

theorem subtree_valid (X : RankData n H) {r : ℕ → ℕ}
    (hv : Tree.Valid r T (H+1) 0 (n+1) 0) (hr : ∀ t : Fin (n+1), r t.val = X.r t)
    (he : e ≤ H+1) (hi : i ∈ X.occupied e) :
    Tree.Valid (X.block e i).rank (T.descend (H+1) e i) e (X.block e i).lo
      ((X.block e i).hi+1) (X.block e i).origin :=
  ((X.canonical_root hv hr).descendant he hi (X.to_root he hi)).block_valid hi

end RankData

namespace Marks.Tree
noncomputable section

/-- A local contribution may inspect the entire subtree below its block. -/
abbrev BlockCost := Tree → ℕ → ℕ → ℕ → ℕ → ℝ

def foldWith (f : BlockCost) : Tree → ℕ → ℕ → ℕ → ℕ → ℝ
  | .gap, _, _, _, _ => 0
  | .leaf, h, j, l, u => if l < u then f .leaf h j l u else 0
  | .node s L R, h, j, l, u =>
    (if l < u then f (.node s L R) h j l u else 0) +
      (foldWith f L (h-1) (2*j) l s + foldWith f R (h-1) (2*j+1) s u)

def blockFold (f : ℕ → ℕ → ℕ → ℕ → ℝ) (T : Tree) (h j l u : ℕ) :=
  T.foldWith (fun _ => f) h j l u

end
end Marks.Tree

namespace RankData
open Marks Finset
noncomputable section
variable {n H h j l u e i : ℕ} {X : RankData n H} {T : Tree}

/-- Contributions at height e in the dyadic interval of (h,j). -/
def sliceSum (X : RankData n H) (f : Tree.BlockCost) (T : Tree) (h j e : ℕ) : ℝ :=
  ∑ i ∈ X.occupied e, if i / 2^(h-e) = j then
    f (T.descend h e i) e i (X.block e i).lo ((X.block e i).hi+1) else 0

def belowSum (X : RankData n H) (f : Tree.BlockCost) (T : Tree) (h j : ℕ) : ℝ :=
  ∑ e ∈ range (h+1), X.sliceSum f T h j e

theorem Canonical.slice_top (hc : X.Canonical T h j l u) (f : Tree.BlockCost) :
    X.sliceSum f T h j h = if l < u then f T h j l u else 0 := by
  simp only [sliceSum, Nat.sub_self, pow_zero, Nat.div_one, Tree.descend_self, sum_ite_eq']
  by_cases hj : j ∈ X.occupied h
  · rw [if_pos hj, if_pos (hc.occupied.mp hj), (hc.endpoints hj).1, (hc.endpoints hj).2]
  · rw [if_neg hj, if_neg (mt hc.occupied.mpr hj)]

theorem slice_step (X : RankData n H) (f : Tree.BlockCost) (he : e ≤ h)
    (j s : ℕ) (L R : Tree) :
    X.sliceSum f (.node s L R) (h+1) j e =
      X.sliceSum f L h (2*j) e + X.sliceSum f R h (2*j+1) e := by
  rw [sliceSum, sliceSum, sliceSum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [ancestor_step he, Tree.descend_step he]
  by_cases ha : i / 2^(h-e) / 2 = j
  · rw [if_pos ha]
    split
    · rw [if_pos (by omega : i / 2^(h-e) = 2*j),
        if_neg (by omega : i / 2^(h-e) ≠ 2*j+1), add_zero]
    · rw [if_neg (by omega : i / 2^(h-e) ≠ 2*j),
        if_pos (by omega : i / 2^(h-e) = 2*j+1), zero_add]
  · rw [if_neg ha, if_neg (by omega : i / 2^(h-e) ≠ 2*j),
      if_neg (by omega : i / 2^(h-e) ≠ 2*j+1), zero_add]

theorem below_absent (X : RankData n H) (f : Tree.BlockCost)
    (hj : j ∉ X.occupied h) (T : Tree) : X.belowSum f T h j = 0 := by
  refine sum_eq_zero fun e he => sum_eq_zero fun i hi => ?_
  have hl := Nat.le_of_lt_succ (mem_range.mp he)
  have ha := X.ancestor_mem hi (h-e)
  rw [Nat.add_sub_of_le hl] at ha
  exact if_neg fun hh : i / 2^(h-e) = j => hj (hh ▸ ha)

/-- Structural decomposition for any valid subtree, including either
missing child. -/
theorem Canonical.below_eq (hc : X.Canonical T h j l u) (f : Tree.BlockCost) :
    X.belowSum f T h j = T.foldWith f h j l u := by
  induction T generalizing h j l u with
  | gap =>
    have hv := hc.valid
    rw [Tree.Valid] at hv
    exact X.below_absent f (mt hc.occupied.mp (by omega)) _
  | leaf =>
    have hv := hc.valid
    cases h with
    | succ h => simp [Tree.Valid] at hv
    | zero =>
      rw [belowSum, sum_range_one, hc.slice_top, Tree.foldWith]
  | node s L R ihL ihR =>
    have hv := hc.valid
    cases h with
    | zero => simp [Tree.Valid] at hv
    | succ h =>
      rw [belowSum, sum_range_succ, hc.slice_top, add_comm, Tree.foldWith,
        Nat.add_sub_cancel, ← ihL hc.children.1, ← ihR hc.children.2,
        belowSum, belowSum, ← sum_add_distrib]
      exact congrArg (_ + ·) (sum_congr rfl fun e he =>
        X.slice_step f (Nat.le_of_lt_succ (mem_range.mp he)) _ _ _ _)

/-- The root sum, allowing a different subtree observable at each block. -/
theorem sum_foldWith (X : RankData n H) {r : ℕ → ℕ}
    (hv : Tree.Valid r T (H+1) 0 (n+1) 0) (hr : ∀ t : Fin (n+1), r t.val = X.r t)
    (f : Tree.BlockCost) :
    (∑ e ∈ range (H+2), ∑ j ∈ X.occupied e,
      f (T.descend (H+1) e j) e j (X.block e j).lo ((X.block e j).hi+1)) =
      T.foldWith f (H+1) 0 0 (n+1) := by
  rw [← (X.canonical_root hv hr).below_eq]
  refine sum_congr rfl fun e he => sum_congr rfl fun i hi => ?_
  exact (if_pos (X.to_root (Nat.le_of_lt_succ (mem_range.mp he)) hi)).symm

/-- Sum an arbitrary local cost over exactly the occupied dyadic blocks. -/
theorem sum_blockFold (X : RankData n H) {r : ℕ → ℕ}
    (hv : Tree.Valid r T (H+1) 0 (n+1) 0) (hr : ∀ t : Fin (n+1), r t.val = X.r t)
    (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    (∑ e ∈ range (H+2), ∑ j ∈ X.occupied e,
      f e j (X.block e j).lo ((X.block e j).hi+1)) =
      T.blockFold f (H+1) 0 0 (n+1) :=
  X.sum_foldWith hv hr (fun _ => f)

end
end RankData
end IntervalSums

namespace IntervalSums.RankData.Canonical

open Marks
variable {n H h j l u : ℕ} {X : RankData n H} {T : Tree}

/-- Induction with the validity and fibre invariants available at every
recursive call. In a vacant interval the user need prove only the empty
case, even when the semantic tree has further empty nodes there. -/
theorem inductionOn (hc : X.Canonical T h j l u)
    {P : Tree → ℕ → ℕ → ℕ → ℕ → Prop}
    (empty : ∀ {V e i a}, X.Canonical V e i a a → P V e i a a)
    (leaf : ∀ {i a b}, X.Canonical .leaf 0 i a b → a < b → P .leaf 0 i a b)
    (step : ∀ {s L R e i a b}, X.Canonical (.node s L R) (e+1) i a b → a < b →
      X.Canonical L e (2*i) a s → X.Canonical R e (2*i+1) s b →
      P L e (2*i) a s → P R e (2*i+1) s b → P (.node s L R) (e+1) i a b) :
    P T h j l u := by
  induction T generalizing h j l u with
  | gap =>
    have hv := hc.valid
    rw [Tree.Valid] at hv
    subst u
    exact empty hc
  | leaf =>
    have hv := hc.valid
    cases h with
    | succ h => simp [Tree.Valid] at hv
    | zero =>
      rcases hv.bounds.1.eq_or_lt with rfl | hl
      · exact empty hc
      · exact leaf hc hl
  | node s L R ihL ihR =>
    have hv := hc.valid
    cases h with
    | zero => simp [Tree.Valid] at hv
    | succ h =>
      rcases hv.bounds.1.eq_or_lt with rfl | hl
      · exact empty hc
      · exact step hc hl hc.children.1 hc.children.2 (ihL hc.children.1) (ihR hc.children.2)

end IntervalSums.RankData.Canonical
