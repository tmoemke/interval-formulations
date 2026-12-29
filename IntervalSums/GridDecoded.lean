/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.NodePlacement

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Absolute endpoint cells from a local target grid

The header determines whether the indicated source block exists.
For an occupied source the two cells depend only on the source, target,
coordinate, distance and precision. The orientation and relative height
encoded by the occurrence do not enter either cell.
-/
namespace IntervalSums.RankData.Cuts
open Classical Upper Upper.NamedKey Upper.NamedKey.PatternRoles
  Upper.NamedKey.ExpandedPositions
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H m u P : ℕ} {C : Cuts} {Ω I : Type}

def cells (p : Placement n m 16 Ω) (w : Context n m P (ExpandedPositions.width 16 m))
    (k : Fin (Full.cap m)) (j : Role m) (a : Bool) : Option (Anchor.Cell × Anchor.Cell) :=
  (read (fun b i => p.coord b i (p.ref b i)) w.1 (paddedColors (j.2.1,a)) (grid j k)).map
    (fun v => (v.first,v.last))

def absoluteCells (X : RankData n H) (h i j' : ℕ) (T : ℕ → ℝ)
    (k : Fin (Full.cap m)) (P : ℕ) : Anchor.Cell × Anchor.Cell :=
  let B := X.block h i
  let D := X.block h j'
  let span := max (T (B.hi+1) - T B.lo) (T (D.hi+1) - T D.lo)
  let v := ShortHeader.absolute P (k,0,0) (T B.lo) (T (B.hi+1)) span
  (v.first,v.last)

def mappedCells (mode : EndpointMode) (X : RankData n H) (h i j' : ℕ) (T : ℕ → ℝ)
    (k : Fin (Full.cap m)) (P : ℕ) : Anchor.Cell × Anchor.Cell :=
  let B := X.block h i
  let D := X.block h j'
  let span := max (T (B.hi+1) - T B.lo) (T (D.hi+1) - T D.lo)
  let v := ShortHeader.absolute P (k,0,0) (T B.lo) (T (B.hi+1)) span
  mode.bounds P h v

private theorem grid_missing (r : Realized n H m u C) (k : Fin (Full.cap m))
    (j : Role m) (a : Bool)
    (h : ¬ ∃ i, i ∈ r.X.occupied (u+j.1.val) ∧ indicates j.2.1 a i (r.x/2^j.1.val)) :
    allBlocks r.cuts r.occ (paddedColors (j.2.1,a)) (grid j k) = none := by
  rw [allBlocks,grid_kept]
  change gridChoice r.cuts r.occ k j.1 (paddedColors.symm (paddedColors (j.2.1,a))) = none
  rw [Equiv.symm_apply_apply,gridChoice,dif_neg h]

variable (node : Ω → Option (Realized n H m u C)) [Fintype I] (d : Heights n I H) (hn : 0 < n)
    {ω : Ω} (r : Realized n H m u C) (hr : node ω = some r)
    (w : Context n m P (ExpandedPositions.width 16 m))
    (hw : w.1 = (placement node d hn).choose P ω)

include hr hw in
theorem cells_eq (k : Fin (Full.cap m)) (j : Role m) (a : Bool) :
    cells (placement node d hn) w k j a =
      if h : ∃ i, i ∈ r.X.occupied (u+j.1.val) ∧ indicates j.2.1 a i (r.x/2^j.1.val)
      then some (mappedCells d.weighted r.X (u+j.1.val) h.choose (r.x/2^j.1.val)
        (d.T (u+j.1.val)) k P)
      else none := by
  have he : (placement node d hn).block ω (paddedColors (j.2.1,a)) (grid j k) =
      allBlocks r.cuts r.occ (paddedColors (j.2.1,a)) (grid j k) := by
    change entries node ω _ _ = _
    rw [entries,hr,Option.bind_some]
  rw [cells,hw,Placement.choose,EndpointMode.read_encode,decode_pack,Placement.entry,he]
  split
  · rename_i h
    rw [grid_assigned r.cuts r.occ k j a h.choose h.choose_spec.1 h.choose_spec.2]
    simp only [Option.map_some,Touching.view]
    unfold mappedCells EndpointMode.bounds
    simp only [placement, Heights.placement, EndpointMode.adapt]
    split <;> rfl
  · rename_i h
    rw [grid_missing r k j a h]
    rfl

end
end IntervalSums.RankData.Cuts
