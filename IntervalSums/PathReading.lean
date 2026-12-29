/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GridOffers

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Reading a verification policy at a physical position

The kind of route and the layer identify the source direction. The
local reference and short header recover the endpoint cells. This
determines the incidence policy without knowing the absolute rank.
-/
namespace IntervalSums.RankData.Cuts
open Classical Upper Upper.NamedKey Upper.NamedKey.GridFit
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions Upper.NamedKey.DownSlots
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H m u x P : ℕ} {C : Cuts} {Ω I : Type} {X : RankData n H}

/-- On an arm the second bit of the copy identifies the source.
Below the source the three colors encode singleton, right and left. -/
def pathDir (z : Fin 16 × Route m) : Option Bool :=
  if (Route.level z.2).isSome then
    if z.1.val = 0 then none else some (decide (z.1.val = 1))
  else some (Arm.colors.symm ⟨z.1.val % 4,Nat.mod_lt _ (by decide)⟩).2

theorem pathDir_arm (a : X.Arm m u x) :
    pathDir (Paths.slot colors (.inl a)) = some a.sourceRight := by
  let c := Arm.colors (a.right,a.sourceRight)
  change some (Arm.colors.symm ⟨c.val % 4,_⟩).2 = _
  rw [show (⟨c.val % 4,Nat.mod_lt _ (by decide)⟩ : Fin 4) = c from
    Fin.ext (Nat.mod_eq_of_lt c.isLt)]
  exact congrArg (fun z => some z.2) (Arm.colors.symm_apply_apply (a.right,a.sourceRight))

theorem pathDir_down (v : X.Down m u x) :
    pathDir (Paths.slot colors (.inr v)) =
      if v.target = v.source then none else some (decide (v.target < v.source)) := by
  change (if v.color.val = 0 then none else some (decide (v.color.val = 1))) = _
  by_cases he : v.target = v.source
  · simp [Visit.color,he]
  by_cases ht : v.target < v.source <;> simp [Visit.color,he,ht]

def pathCells (p : Placement n m 16 Ω) (w : Context n m P (ExpandedPositions.width 16 m))
    (z : Fin 16 × Route m) : Option (Anchor.Cell × Anchor.Cell) :=
  (read (fun b i => p.coord b i (p.ref b i)) w.1 z.1 (Route.source z.2)).map
    (fun v => (v.first,v.last))

def pathPolicy (p : Placement n m 16 Ω) (w : Context n m P (ExpandedPositions.width 16 m))
    [Fintype I] (d : Heights n I H) (u : ℕ) (α : I → ℝ) (z : Fin 16 × Route m) :=
  d.policy (levelAt u (Route.source z.2)) α (pathDir z) (pathCells p w z)

/-- The absolute cells do not depend on the local reference or the header tags. -/
def blockCells (mode : EndpointMode) (h : ℕ) (B D : Marks.Block) (T : ℕ → ℝ) (k : Fin (Full.cap m)) (P : ℕ) :
    Anchor.Cell × Anchor.Cell :=
  let span := max (T (B.hi+1) - T B.lo) (T (D.hi+1) - T D.lo)
  let v := ShortHeader.absolute P (k,0,0) (T B.lo) (T (B.hi+1)) span
  mode.bounds P h v

private theorem cast_blocks {k : Fin (Full.cap m)} {i j : ℕ}
    (B : Touching n k i) (h : i = j) :
    let D : Touching n k j := h ▸ B
    D.source = B.source ∧ D.target = B.target := by
  subst j
  exact ⟨rfl,rfl⟩

theorem down_blocks (ok : C.Correct X m u x) (v : X.Down m u x) :
    (pathBlock colors ok (.inr v)).source = v.src ∧
    (pathBlock colors ok (.inr v)).target = v.dst :=
  cast_blocks v.touching ok.left.symm

variable (node : Ω → Option (Realized n H m u C)) [Fintype I] (d : Heights n I H) (hn : 0 < n)
    {ω : Ω} (r : Realized n H m u C) (hr : node ω = some r)
    (w : Context n m P (ExpandedPositions.width 16 m))
    (hw : w.1 = (placement node d hn).choose P ω)

include hr hw in
theorem pathCells_eq (z : r.X.Paths m u r.x) :
    let loc := Paths.slot colors z
    let B := pathBlock colors r.cuts z
    pathCells (placement node d hn) w loc = some
      (blockCells d.weighted (levelAt u (Route.source loc.2)) B.source B.target (d.T (levelAt u (Route.source loc.2))) loc.2.1 P) := by
  intro loc B
  have he : (placement node d hn).block ω loc.1 (Route.source loc.2) = some B := by
    change entries node ω loc.1 (Route.source loc.2) = _
    rw [entries,hr,Option.bind_some]
    exact path_assigned r.cuts r.occ z
  rw [pathCells,hw,Placement.choose,EndpointMode.read_encode,decode_pack,Placement.entry,he]
  simp only [Option.map_some,Touching.view]
  unfold blockCells EndpointMode.bounds
  simp only [placement, Heights.placement, EndpointMode.adapt]
  split <;> rfl

include hr hw in
theorem pathCells_arm (a : r.X.Arm m u r.x) :
    pathCells (placement node d hn) w (Paths.slot colors (.inl a)) =
      some (mappedCells d.weighted r.X a.h a.blockIndex (if a.sourceRight then a.i else a.i+1)
        (d.T a.h) a.k P) := by
  refine (pathCells_eq node d hn r hr w hw (.inl a)).trans ?_
  change some (blockCells d.weighted (levelAt u (Route.source a.route))
    (if a.sourceRight then r.X.block a.h (a.i+1) else r.X.block a.h a.i)
    (if a.sourceRight then r.X.block a.h a.i else r.X.block a.h (a.i+1))
    (d.T (levelAt u (Route.source a.route))) a.k P) = _
  rw [arm_level]
  cases e : a.sourceRight <;> simp [Arm.blockIndex,e] <;> rfl

include hr hw in
theorem pathCells_down (v : r.X.Down m u r.x) :
    pathCells (placement node d hn) w (Paths.slot colors (.inr v)) =
      some (mappedCells d.weighted r.X (u+v.depth) v.source v.target (d.T (u+v.depth)) v.k P) := by
  refine (pathCells_eq node d hn r hr w hw (.inr v)).trans ?_
  rw [(down_blocks r.cuts v).1,(down_blocks r.cuts v).2]
  rfl

variable (α : I → ℝ)

include hr hw in
theorem pathPolicy_eq (z : r.X.Paths m u r.x) :
    let loc := Paths.slot colors z
    let B := pathBlock colors r.cuts z
    let h := levelAt u (Route.source loc.2)
    pathPolicy (placement node d hn) w d u α loc =
      d.policy h α (pathDir loc) (some (blockCells d.weighted h B.source B.target (d.T h) loc.2.1 P)) := by
  dsimp only
  rw [pathPolicy,pathCells_eq node d hn r hr w hw z]

include hr hw in
theorem pathPolicy_arm (a : r.X.Arm m u r.x) :
    pathPolicy (placement node d hn) w d u α (Paths.slot colors (.inl a)) =
      d.policy a.h α (some a.sourceRight)
        (some (mappedCells d.weighted r.X a.h a.blockIndex (if a.sourceRight then a.i else a.i+1)
          (d.T a.h) a.k P)) := by
  rw [pathPolicy,pathDir_arm,pathCells_arm node d hn r hr w hw a]
  exact congrArg (fun h => d.policy h α _ _) (arm_level a)

include hr hw in
theorem pathPolicy_down (v : r.X.Down m u r.x) :
    pathPolicy (placement node d hn) w d u α (Paths.slot colors (.inr v)) =
      d.policy (u+v.depth) α (if v.target = v.source then none else some (decide (v.target < v.source)))
        (some (mappedCells d.weighted r.X (u+v.depth) v.source v.target (d.T (u+v.depth)) v.k P)) := by
  rw [pathPolicy,pathDir_down,pathCells_down node d hn r hr w hw v]
  rfl

end
end IntervalSums.RankData.Cuts
