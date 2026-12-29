/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GramLeafPath

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Checking a single physical descriptor

At every requested leaf, only the mark indices in the named cell and its
parent are required. No guess of the intermediate subdivision is needed.
-/
namespace IntervalSums.Anchor.Subdivision.Slice
open Classical Finset Comparison.Pivot Comparison.Pivot.Band
noncomputable section

variable {a D d f : ℕ} {z : ℕ → ℝ} {g : ℝ} {c : Cell}
    (W : Witness z D a d f (perfect a).size g c) (hz : Monotone z)

theorem block_enclosed {i : ℕ} (hi : i < (perfect a).size) :
    block (perfect a).size W.path i =
      enclosed (perfect a).size z (follow c (W.path i)) := by
  have ht := ((leaf_path_iff W hi _).mp rfl).2
  ext j
  rw [mem_block,mem_enclosed]
  exact and_congr_right (fun hj => (leaf_path_iff W hj _).trans (and_iff_left ht))

def first (s : Finset ℕ) := if h : s.Nonempty then s.min' h else 0

def aligned (f D i : ℕ) (p : List Bool) (s : Finset ℕ)
    (fine : Bool) (l m : ℕ) : Prop :=
  if s.card ≤ D^4 ∧ p.length < f+1 then
    fine = true ∧ l = first s ∧ m = s.card
  else fine = false ∧ l = i ∧ m = 1

theorem leaf_aligned {i : Fin (perfect a).size}
    {u : LeafName (perfect a).size D f} (hp : W.path ((perfect a).orderAt 0 i) = u.path) :
    W.leaf hz i = u ↔ aligned f D ((perfect a).orderAt 0 i) u.path
      (enclosed (perfect a).size z (follow c u.path)) u.fine u.first u.n := by
  rw [← hp, ← block_enclosed W (i := (perfect a).orderAt 0 i) (rankEquiv (perfect a) i).isLt]
  let j := rankEquiv (perfect a) i
  change _ ↔ aligned f D j.val (W.path j.val) (block _ W.path j.val) _ _ _
  unfold Witness.leaf LeafName.label aligned
  by_cases he : LeafName.fineAt (perfect a).size D f W.path j.val
  · rw [dif_pos he]
    unfold LeafName.fineAt at he
    rw [if_pos he]
    exact ⟨fun h => by rw [← h]; exact ⟨rfl,rfl,rfl⟩,
      fun h => LeafName.ext hp h.1.symm h.2.1.symm h.2.2.symm⟩
  · rw [dif_neg he]
    unfold LeafName.fineAt at he
    rw [if_neg he]
    exact ⟨fun h => by rw [← h]; exact ⟨rfl,rfl,rfl⟩,
      fun h => LeafName.ext hp h.1.symm h.2.1.symm h.2.2.symm⟩

def Checks (a D : ℕ) {f : ℕ} (g : ℝ) (c : Cell) (S : Cell → Finset ℕ)
    (i : Fin (perfect a).size) (u : LeafName (perfect a).size D f) : Prop :=
  let p := u.path
  let v := follow c p
  let b := follow c p.dropLast
  let j := (perfect a).orderAt 0 i
  j ∈ S v ∧ (p ≠ [] ∧ ¬ need D a (p.length-1) g (S v) v ∧
    (1 < p.length → need D a (p.dropLast.length-1) g (S b) b)) ∧
    aligned f D j p (S v) u.fine u.first u.n

theorem leaf_iff (i : Fin (perfect a).size) (u : LeafName (perfect a).size D f) :
    W.leaf hz i = u ↔ Checks a D g c (enclosed (perfect a).size z) i u := by
  let j := (perfect a).orderAt 0 i
  have hj : j < (perfect a).size := (rankEquiv (perfect a) i).isLt
  have he : j ∈ enclosed (perfect a).size z (follow c u.path) ∧
      final (perfect a).size z D a g c u.path ↔ W.path j = u.path := by
    rw [mem_enclosed,and_iff_right hj,leaf_path_iff W hj]
  unfold final at he
  unfold Checks
  dsimp only
  rw [← and_assoc, he]
  exact ⟨fun h =>
    let hp := (W.leaf_path hz i).symm.trans (congrArg LeafName.path h)
    ⟨hp,(leaf_aligned W hz hp).mp h⟩,
    fun h => (leaf_aligned W hz h.1).mpr h.2⟩

theorem checks_congr {S T : Cell → Finset ℕ} {i : Fin (perfect a).size}
    {u : LeafName (perfect a).size D f}
    (ht : S (follow c u.path) = T (follow c u.path))
    (hb : S (follow c u.path.dropLast) = T (follow c u.path.dropLast)) :
    Checks a D g c S i u ↔ Checks a D g c T i u := by simp only [Checks,ht,hb]

end
end IntervalSums.Anchor.Subdivision.Slice
