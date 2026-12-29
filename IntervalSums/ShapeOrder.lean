/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.AnchorBuild
public import Mathlib.Data.Finset.Sort

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reading the paths of a subdivision in mark order

For monotone coordinates, every index routed to the left child is
smaller than every index routed to the right child. In particular,
indices tied at the midpoint all appear in the right subtree.
-/
namespace IntervalSums.Anchor.Subdivision
open Finset Classical
noncomputable section

def locate (v : ℝ) (c : Cell) : Shape → List Bool
  | .leaf _ => []
  | .fork l r =>
    if v < (right c).lo then false :: locate v (left c) l
    else true :: locate v (right c) r

variable {z : ℕ → ℝ} {D m L d f n : ℕ} {g : ℝ} {s : Finset ℕ}
    {c : Cell} {x l r : Shape} {K b e : ℕ → Cell}

theorem sort_split (s : Finset ℕ) (c : Cell) (hz : Monotone z) :
    s.sort (· ≤ ·) = (Lset s z c).sort (· ≤ ·) ++ (Rset s z c).sort (· ≤ ·) := by
  let a := (Lset s z c).sort (· ≤ ·)
  let b := (Rset s z c).sort (· ≤ ·)
  have lt (i) (hi : i ∈ a) (j) (hj : j ∈ b) : i < j := by
    have hl := (mem_filter.mp (mem_sort _ |>.mp hi)).2
    have hr := (mem_filter.mp (mem_sort _ |>.mp hj)).2
    exact lt_of_not_ge fun h => hr ((hz h).trans_lt hl)
  have hd : (a ++ b).Nodup :=
    List.pairwise_append.mpr ⟨sort_nodup _ _,sort_nodup _ _,fun i hi j hj => (lt i hi j hj).ne⟩
  have ho : (a ++ b).Pairwise (· ≤ ·) :=
    List.pairwise_append.mpr ⟨pairwise_sort _ _,pairwise_sort _ _,fun i hi j hj => (lt i hi j hj).le⟩
  have he : (a ++ b).toFinset = s := by
    ext i
    simp only [List.mem_toFinset,List.mem_append,a,b,mem_sort,Lset,Rset,mem_filter]
    tauto
  have h := (List.toFinset_sort (· ≤ ·) hd).mpr ho
  rw [he] at h
  exact h

private theorem split_paths
    (hl : l.paths = (Lset s z c).sort.map (fun i => locate (z i) (left c) l))
    (hr : r.paths = (Rset s z c).sort.map (fun i => locate (z i) (right c) r))
    (hz : Monotone z) :
    forestPaths l r = s.sort.map (fun i => locate (z i) c (.fork l r)) := by
  rw [forestPaths,hl,hr,List.map_map,List.map_map,sort_split s c hz,List.map_append]
  apply congrArg₂ List.append
  · refine List.map_congr_left fun i hi => ?_
    rw [locate,if_pos (show z i < (right c).lo from (mem_filter.mp (mem_sort _ |>.mp hi)).2)]
    rfl
  · refine List.map_congr_left fun i hi => ?_
    rw [locate,if_neg (show ¬z i < (right c).lo from (mem_filter.mp (mem_sort _ |>.mp hi)).2)]
    rfl

theorem Builds.paths_eq (h : Builds z D m L g d f s c x K) (hz : Monotone z) :
    x.paths = (s.sort (· ≤ ·)).map (fun i => locate (z i) c x) := by
  induction h with
  | leaf => simp [Shape.paths,locate]
  | fork _ _ _ hl hr => exact split_paths hl hr hz

theorem forest_order
    (hl : Builds z D m L g 0 f (Lset (range n) z c) (left c) l b)
    (hr : Builds z D m L g 0 f (Rset (range n) z c) (right c) r e) (hz : Monotone z) :
    forestPaths l r = (List.range n).map (fun i => locate (z i) c (.fork l r)) := by
  rw [← sort_range]
  exact split_paths (hl.paths_eq hz) (hr.paths_eq hz) hz

end
end IntervalSums.Anchor.Subdivision
