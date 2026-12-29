/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AnchorCode
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Realizing selected descriptors by pruning

Every ordered sublist of the original marks has a pruned tree giving
exactly their paths, with no change of orientation. The level witnesses
used in the encoding bound are obtained from the full split rule before
pruning. Their multiplicities count *all* original marks in those cells.
-/

namespace IntervalSums.Anchor
open Finset

variable {q s D j t m : ℕ}

theorem SplitLevel.zero (q s D j : ℕ) : SplitLevel q s D j 0 :=
  ⟨Nat.zero_le _, fun i => Fin.elim0 i, by simp, fun i => Fin.elim0 i⟩

theorem SplitLevel.add {q' s' t' : ℕ} (a : SplitLevel q s D j t)
    (b : SplitLevel q' s' D j t') : SplitLevel (q+q') (s+s') D j (t+t') := by
  obtain ⟨f, hf, hf'⟩ := a.groups
  obtain ⟨g, hg, hg'⟩ := b.groups
  refine ⟨Nat.add_le_add a.selected b.selected, Fin.append f g, ?_, ?_⟩
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    exact Nat.add_le_add hf hg
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro k; rw [Fin.append_left]; exact hf' k
    · intro k; rw [Fin.append_right]; exact hg' k

namespace Shape

def paths : Shape → List (List Bool)
  | .leaf n => List.replicate n []
  | .fork l r => l.paths.map (false :: ·) ++ r.paths.map (true :: ·)

theorem paths_length (x : Shape) : x.paths.length = x.marks := by
  induction x <;> simp [paths, marks, *]

/-- Every retained split must satisfy the two multiplicity tests once
the base subdivision depth m has been reached. -/
def Allowed (m D : ℕ) : ℕ → Shape → Prop
  | _, .leaf _ => True
  | d, .fork l r =>
    (∀ j, d = m+j → D^4 < l.marks + r.marks ∧ 2^j < (l.marks + r.marks)^(D-1)) ∧
    Allowed m D (d+1) l ∧ Allowed m D (d+1) r

inductive Restricts : Shape → Shape → Prop
  | empty (x : Shape) : Restricts x (.leaf 0)
  | leaf {n k : ℕ} (hk : k ≤ n) : Restricts (.leaf n) (.leaf k)
  | fork {l r x y : Shape} (hl : Restricts l x) (hr : Restricts r y)
      (hp : 0 < x.marks + y.marks) : Restricts (.fork l r) (.fork x y)

theorem Restricts.pruned {x y : Shape} (h : x.Restricts y) : y.Pruned := by
  induction h with
  | empty => exact trivial
  | leaf => exact trivial
  | fork _ _ hp hl hr => exact ⟨hp, hl, hr⟩

theorem restrict_paths (x : Shape) {u : List (List Bool)} (hu : u.Sublist x.paths) :
    ∃ y, x.Restricts y ∧ y.paths = u := by
  induction x generalizing u with
  | leaf n =>
    obtain ⟨k, hk, rfl⟩ := List.sublist_replicate_iff.mp hu
    exact ⟨.leaf k, .leaf hk, rfl⟩
  | fork l r hl hr =>
    by_cases hz : u = []
    · exact ⟨.leaf 0, .empty _, hz.symm⟩
    obtain ⟨a, b, rfl, ha, hb⟩ := List.sublist_append_iff.mp hu
    obtain ⟨a', ha', rfl⟩ := List.sublist_map_iff.mp ha
    obtain ⟨b', hb', rfl⟩ := List.sublist_map_iff.mp hb
    obtain ⟨x, hx, rfl⟩ := hl ha'
    obtain ⟨y, hy, rfl⟩ := hr hb'
    have hh : 0 < x.marks + y.marks := by
      have hh := List.length_pos_iff.mpr hz
      simpa only [List.length_append, List.length_map, paths_length] using hh
    exact ⟨.fork x y, .fork hx hy hh, rfl⟩

theorem Restricts.split_level {x y : Shape} (h : x.Restricts y) {d i : ℕ}
    (hx : Allowed m D d x) (hi : d+i = m+j) :
    SplitLevel x.marks y.marks D j (y.level i) := by
  induction h generalizing i d with
  | empty => exact SplitLevel.zero _ _ _ _
  | leaf => exact SplitLevel.zero _ _ _ _
  | @fork l r x y _ _ hp hl hr =>
    cases i with
    | zero =>
      refine ⟨hp, fun _ => l.marks + r.marks, ?_, fun _ => hx.1 j hi⟩
      simp [level, marks]
    | succ i =>
      exact (hl hx.2.1 (i := i) (by omega)).add (hr hx.2.2 (i := i) (by omega))

end Shape

def forestPaths (l r : Shape) : List (List Bool) :=
  l.paths.map (false :: ·) ++ r.paths.map (true :: ·)

/-- Supply the chosen indices and offsets together with their selected
paths in order. Relative paths include the choice between the two roots.
For any sublist of size s there is a bounded description recovering it. -/
theorem describe (l r : Shape) (hl : Shape.Allowed m D 0 l) (hr : Shape.Allowed m D 0 r)
    (hcount : l.marks + r.marks ≤ 2^m) (u : List (List Bool))
    (hu : u.Sublist (forestPaths l r)) (hs : u.length = s)
    (indices : ListCode.Lists s (2^m)) (offsets : Fin s → Offset D) :
    ∃ x : Description m s D, forestPaths x.left x.right = u ∧
      x.indices = indices ∧ x.offsets = offsets := by
  obtain ⟨a, b, rfl, ha, hb⟩ := List.sublist_append_iff.mp hu
  obtain ⟨a', ha', rfl⟩ := List.sublist_map_iff.mp ha
  obtain ⟨b', hb', rfl⟩ := List.sublist_map_iff.mp hb
  obtain ⟨x, hx, rfl⟩ := l.restrict_paths ha'
  obtain ⟨y, hy, rfl⟩ := r.restrict_paths hb'
  simp only [List.length_append, List.length_map, Shape.paths_length] at hs
  have hd (j : ℕ) : SplitLevel (2^m) s D j (x.level (m+j) + y.level (m+j)) := by
    have hh := (hx.split_level (j := j) (i := m+j) hl (Nat.zero_add _)).add
      (hy.split_level (j := j) (i := m+j) hr (Nat.zero_add _))
    rw [hs] at hh
    obtain ⟨f, ht, hf⟩ := hh.groups
    exact ⟨hh.selected, f, ht.trans hcount, hf⟩
  exact ⟨⟨x, y, hs, ⟨hx.pruned, hy.pruned⟩, hd, indices, offsets⟩, rfl, rfl, rfl⟩

end IntervalSums.Anchor
