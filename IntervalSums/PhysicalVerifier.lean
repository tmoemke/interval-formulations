/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PhysicalDescriptor
public import IntervalSums.BandRisk

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Checking one retained mark against its physical coordinate

The verifier follows the retained path from the header and reads the
raw number at the specified local precision. Its inputs contain no
other mark, tree shape or response. The equalities hold for every
comparison tape, including tapes on which the comparison can err.
-/
namespace IntervalSums.Comparison.Pivot.Band.LeafName
open Anchor.Subdivision

noncomputable def readRaw {m D f : ℕ} (c : Anchor.Cell) (d : ℕ)
    (u : LeafName m D f) (v : ℝ) : Number d :=
  raw (follow c u.path) (u.bits d) d v

end IntervalSums.Comparison.Pivot.Band.LeafName

namespace IntervalSums.Anchor.Subdivision.Witness
open Finset Comparison.Pivot.Band
noncomputable section

variable {z : ℕ → ℝ} {a D d f : ℕ} {g : ℝ} {c : Cell}
    (W : Witness z D a d f (perfect a).size g c) (hz : Monotone z)
    {K : Finset (Fin (perfect a).size)} {i : Fin (perfect a).size}

def retained (K : Finset (Fin (perfect a).size)) (i : Fin (perfect a).size) :=
  let G := profile a D d f c
  let A := admitPaths a D d f c
  G.name A K (G.forget A (subset_univ K) (W.full hz)) i

theorem retained_eq (hi : i ∈ (perfect a).kept K) :
    W.retained hz K i = W.leaf hz i :=
  ((profile a D d f c).name_forget _ (subset_univ K) (W.full hz) i hi).symm.trans
    (W.name_full hz i)

theorem retained_contains (hi : i ∈ (perfect a).kept K) :
    (follow c (W.retained hz K i).path).Contains (z ((perfect a).orderAt 0 i)) := by
  rw [W.retained_eq hz hi,W.leaf_path hz i]
  exact locate_inside (W.inside _ (rankEquiv (perfect a) i).isLt) (.fork W.l W.r)

theorem read_raw (hi : i ∈ (perfect a).kept K) :
    (W.retained hz K i).readRaw c d (z ((perfect a).orderAt 0 i)) = W.value hz i := by
  rw [W.retained_eq hz hi]
  rfl

theorem read_position (hi : i ∈ (perfect a).kept K) :
    let u := W.retained hz K i
    (profile a D d f c).V u (u.readRaw c d (z ((perfect a).orderAt 0 i))) =
      (merge z c W.b W.e ((perfect a).orderAt 0 i)).lo := by
  dsimp only
  rw [W.read_raw hz hi,W.retained_eq hz hi]
  exact W.read_value hz i

theorem read_truthful (hi : i ∈ (perfect a).kept K) {p T : ℕ} (t : Comparison.Tape p T) :
    Comparison.truthful t ((W.retained hz K i).readRaw c d (z ((perfect a).orderAt 0 i))) =
      Comparison.truthful t (W.value hz i) :=
  congrArg (Comparison.truthful t) (W.read_raw hz hi)

/-- Two realizations can differ even in their request sets. Equal
visible inputs force agreement of the raw number, the merged origin
and every truthful reply at the mark. -/
theorem verifier_unique {z' : ℕ → ℝ} {g' : ℝ}
    (W' : Witness z' D a d f (perfect a).size g' c) (hz' : Monotone z')
    {J : Finset (Fin (perfect a).size)} {j : Fin (perfect a).size}
    (hi : i ∈ (perfect a).kept K) (hj : j ∈ (perfect a).kept J)
    (hu : W.retained hz K i = W'.retained hz' J j)
    (hv : z ((perfect a).orderAt 0 i) = z' ((perfect a).orderAt 0 j)) :
    W.value hz i = W'.value hz' j ∧
    (merge z c W.b W.e ((perfect a).orderAt 0 i)).lo =
      (merge z' c W'.b W'.e ((perfect a).orderAt 0 j)).lo ∧
    ∀ {p T : ℕ} (t : Comparison.Tape p T),
      Comparison.truthful t (W.value hz i) = Comparison.truthful t (W'.value hz' j) := by
  have hr : W.value hz i = W'.value hz' j := by
    rw [← W.read_raw hz hi,← W'.read_raw hz' hj,hu,hv]
  refine ⟨hr,?_,fun t => congrArg (Comparison.truthful t) hr⟩
  rw [← W.read_position hz hi,← W'.read_position hz' hj,hu,hv]

end
end IntervalSums.Anchor.Subdivision.Witness
