/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PhysicalNames
public import IntervalSums.Located
public import IntervalSums.LocatedGrid
public import IntervalSums.AnchorWitness
public import IntervalSums.BandSize

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# From a rank subdivision to the descriptor of its pivot tree

The same construction gives the leaf paths, offsets and raw numbers.
In particular, the pruned shapes in the counting argument and the
positions in the error estimate come from the same subdivision.
-/
namespace IntervalSums.Anchor.Subdivision.Witness
open Classical Finset Comparison.Pivot Comparison.Pivot.Band
noncomputable section

variable {z : ℕ → ℝ} {a D d f : ℕ} {g : ℝ} {c : Cell}
    (W : Witness z D a d f (perfect a).size g c) (hz : Monotone z)

abbrev profile (a D d f : ℕ) (c : Cell) :=
  LeafName.cells (perfect a).size D f d c

abbrev header (a D d f : ℕ) (c : Cell) :=
  LeafName.naming (perfect a).size D f d c

def path (i : ℕ) := locate (z i) c (.fork W.l W.r)

theorem consecutive (hz : Monotone z) : Consecutive (perfect a).size W.path :=
  locate_consecutive _ hz _ _

theorem depth (i : ℕ) (hi : i < (perfect a).size) : (W.path i).length ≤ f+1 :=
  (forest_grid W.hl W.hr i hi).1

def leaf (i : Fin (perfect a).size) :=
  LeafName.label _ D f W.path (W.consecutive hz) W.depth
    (rankEquiv (perfect a) i) (rankEquiv (perfect a) i).isLt

def assignments (i : (perfect a).kept univ) := W.leaf hz i.val

theorem leaf_path (i : Fin (perfect a).size) :
    (W.leaf hz i).path = W.path ((perfect a).orderAt 0 i) :=
  LeafName.path_label ..

theorem path_list :
    pathsOf (header a D d f c).path univ (W.assignments hz) = forestPaths W.l W.r := by
  rw [forest_order W.hl W.hr hz]
  change List.ofFn (fun j => (W.leaf hz (inOrder (x := perfect a) univ j).val).path) =
    (List.range (perfect a).size).map W.path
  apply List.ext_getElem
  · simp [kept_univ]
  intro i hi hj
  rw [List.getElem_ofFn,List.getElem_map,List.getElem_range,W.leaf_path,inOrder_univ]

theorem accepted :
    ((header a D d f c).admissible a (perfect a)).accept univ (W.assignments hz) := by
  apply Cells.Naming.of_forest _ _ W.left_rule W.right_rule
    (W.count.le.trans (by rw [perfect_size]; exact Nat.sub_le _ _))
  rw [W.path_list hz]

theorem ordered {i j : Fin (perfect a).size} (h : (perfect a).leftOf i j) :
    W.leaf hz i = W.leaf hz j ∨
    (profile a D d f c).precedes (W.leaf hz i) (W.leaf hz j) :=
  LeafName.label_order _ D f W.path (W.consecutive hz) W.depth c d
    (fun _ _ hij => locate_order (hz hij) c (.fork W.l W.r)) h (rankEquiv _ j).isLt

def full : (header a D d f c).Data a (x := perfect a) univ := by
  refine ⟨W.assignments hz,W.accepted hz,?_,?_⟩
  · intro i
    have h := LeafName.label_range _ D f W.path (W.consecutive hz) W.depth
      (rankEquiv (perfect a) i.val) (rankEquiv (perfect a) i.val).isLt
    exact ⟨h.2.1,h.2.2.1⟩
  intro i j
  rcases lt_trichotomy (rankEquiv (perfect a) i.val) (rankEquiv (perfect a) j.val) with h|h|h
  · exact (W.ordered hz h).imp_right Or.inl
  · exact Or.inl (congrArg (W.leaf hz) ((rankEquiv _).injective h))
  · exact (W.ordered hz h).imp Eq.symm Or.inr

abbrev admitPaths (a D d f : ℕ) (c : Cell) :=
  (header a D d f c).admissible a (perfect a)

theorem name_full (i : Fin (perfect a).size) :
    (profile a D d f c).name (admitPaths a D d f c) univ (W.full hz) i = W.leaf hz i :=
  (profile a D d f c).name_at _ (W.full hz) ((perfect a).subset_kept univ (mem_univ i))

def value (i : Fin (perfect a).size) : Comparison.Number d :=
  raw (follow c (W.leaf hz i).path) ((W.leaf hz i).bits d) d (z ((perfect a).orderAt 0 i))

theorem value_order {i j : Fin (perfect a).size} (h : (perfect a).leftOf i j)
    (he : W.leaf hz i = W.leaf hz j) : W.value hz i ≤ W.value hz j := by
  unfold value
  rw [he]
  exact raw_mono _ _ _ (hz h.le)

theorem read_value (i : Fin (perfect a).size) :
    (profile a D d f c).V (W.leaf hz i) (W.value hz i) =
      (merge z c W.b W.e ((perfect a).orderAt 0 i)).lo := by
  let j := (perfect a).orderAt 0 i
  have hj : j < (perfect a).size := (rankEquiv (perfect a) i).isLt
  have hw : 0 < (follow c (W.leaf hz i).path).width := by
    rw [follow_width,W.width]
    positivity
  have ht : (W.leaf hz i).bits d ≤ d := by
    unfold LeafName.bits
    split
    · exact min_le_right _ _
    exact Nat.zero_le _
  have hv : (follow c (W.leaf hz i).path).Contains (z j) := by
    rw [W.leaf_path hz i]
    exact locate_inside (W.inside j hj) (.fork W.l W.r)
  refine (raw_spec _ _ _ _ hw ht hv).trans ?_
  have hb : (W.leaf hz i).bits d = levels D d (f+1 - (W.path j).length)
      (block (perfect a).size W.path j) := LeafName.bits_label ..
  rw [hb,W.leaf_path hz i]
  exact congrArg Cell.lo (forest_grid W.hl W.hr j hj).2.symm

theorem leaf_end (i : Fin (perfect a).size) :
    (W.leaf hz i).first + (W.leaf hz i).n ≤ (perfect a).size :=
  (LeafName.label_range _ D f W.path (W.consecutive hz) W.depth
    (rankEquiv (perfect a) i) (rankEquiv (perfect a) i).isLt).2.2.2.2

end
end IntervalSums.Anchor.Subdivision.Witness
