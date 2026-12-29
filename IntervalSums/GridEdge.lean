/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.NodePlacement

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Agreement of the two assigned grids at an actual rank edge

The child remembers one more level of depth. Its parent uses the same
source, the same target and the same coordinate system. The first
physical cut of the tuple can change. Its header can change as well.
-/
namespace IntervalSums.RankData.Cuts
open Classical Upper Upper.NamedKey Upper.NamedKey.PatternRoles
  Upper.NamedKey.ExpandedPositions
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H m u P : ℕ} {C C' : Cuts} {Ω I : Type}
  (r : Realized n H m u C) (r' : Realized n H m (u+1) C')
  (hX : r'.X = r.X) (hx : r'.x = r.x/2) (z : Linked m)

theorem level_parent : u+1+(parent z).1.val = u+z.val.1.val :=
  height_parent u z

include hx in
theorem target_parent :
    r'.x / 2^(parent z).1.val = r.x / 2^z.val.1.val := by
  rw [hx,Nat.div_div_eq_div_mul,← depth z,pow_succ']

variable (a : Bool) (i : ℕ)
    (hi : i ∈ r.X.occupied (u+z.val.1.val))
    (he : indicates z.val.2.1 a i (r.x/2^z.val.1.val))

include hX hi in
theorem occupied_parent : i ∈ r'.X.occupied (u+1+(parent z).1.val) := by
  rw [level_parent,hX]
  exact hi

include hx he in
theorem indicates_parent : indicates (parent z).2.1 a i (r'.x/2^(parent z).1.val) := by
  rw [target_parent r r' hx z]
  exact he

variable (node : Ω → Option (Realized n H m u C))
    (node' : Ω → Option (Realized n H m (u+1) C'))
    [Fintype I] (d : Heights n I H) (hn : 0 < n)
    {ω : Ω} (hr : node ω = some r) (hr' : node' ω = some r')
    (w w' : Context n m P (ExpandedPositions.width 16 m))
    (hw : w.1 = (placement node d hn).choose P ω)
    (hw' : w'.1 = (placement node' d hn).choose P ω)
    (seed : w.2 = w'.2)

include hX hx hi he hr hr' hw hw' seed in
theorem grid_edge (k : Fin (Full.cap m)) :
    ((placement node' d hn).data w' (paddedColors ((parent z).2.1,a)) (grid (parent z) k)).point ω =
      ((placement node d hn).data w (paddedColors (z.val.2.1,a)) (grid z.val k)).point ω := by
  rw [grid_point node' d hn r' hr' w' hw' k (parent z) a i
        (occupied_parent r r' hX z i hi) (indicates_parent r r' hx z a i he),
      grid_point node d hn r hr w hw k z.val a i hi he]
  simp only [Touching.origin,Touching.span,gridBlock]
  congr 1 <;> first | exact seed.symm | simp only [level_parent,hX,target_parent r r' hx z]

end
end IntervalSums.RankData.Cuts
