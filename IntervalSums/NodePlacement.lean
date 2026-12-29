/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.NodeGrid

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# An objective-independent placement from local cuts and occupied ranks

Fix the cuts of the ordinary tuple. At a sample it is either absent or
represents an occupied rank node. Use only its cuts, level and the site
to determine the physical reference and height class. The placement
serves every eligible grid position and all verification paths at once.
-/
namespace IntervalSums.RankData.Cuts
open Classical Upper Upper.NamedKey Upper.NamedKey.PatternRoles
  Upper.NamedKey.ExpandedPositions Upper.NamedKey.DownSlots
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H m u P : ℕ} {C : Cuts} {Ω I : Type}

structure Realized (n H m u : ℕ) (C : Cuts) where
  X : RankData n H
  x : ℕ
  occ : x ∈ X.occupied u
  cuts : C.Correct X m u x

def levelAt (u : ℕ) (i : Source m) :=
  match i.2 with
  | .inl t => u - t.val
  | .inr (.inl t) => u + t.val
  | .inr (.inr (t,_)) => u + t.val

theorem arm_level {X : RankData n H} {x : ℕ} (a : X.Arm m u x) :
    levelAt u (Route.source a.route) = a.h := by
  change u - a.t = a.h
  have := a.height
  omega

theorem down_level {X : RankData n H} {x : ℕ} (v : X.Down m u x) :
    levelAt u (Route.source v.route) = u + v.depth := rfl

variable (node : Ω → Option (Realized n H m u C))

def entries (ω : Ω) (b : Fin 16) (i : Source m) :=
  (node ω).bind fun r => allBlocks r.cuts r.occ b i

variable [Fintype I] (d : Heights n I H) (hn : 0 < n)

def placement : Placement n m 16 Ω :=
  d.placement (fun _ i => levelAt u i) (C.ref colors) (entries node) hn

variable {ω : Ω} (r : Realized n H m u C) (hr : node ω = some r)
    (w : Context n m P (ExpandedPositions.width 16 m))
    (hw : w.1 = (placement node d hn).choose P ω)

include hr hw in
theorem enabled (z : r.X.Paths m u r.x) :
    Placement.enabled w.1 (Paths.slot colors z) := by
  rw [Paths.enabled colors (placement node d hn) w.1 ω hw z]
  let j := pathIndex colors r.X m u r.x z
  change (entries node ω j.1 j.2).isSome
  rw [entries,hr,Option.bind_some]
  exact Option.isSome_iff_exists.mpr ⟨_,path_assigned r.cuts r.occ z⟩

include hr hw in
theorem path_point (z : r.X.Paths m u r.x) :
    let j := pathIndex colors r.X m u r.x z
    let h := levelAt u j.2
    ((placement node d hn).data w j.1 j.2).point ω =
      (pathBlock colors r.cuts z).origin (d.T h) (d.separated h) (d.start h).ge w.2 := by
  intro j h
  apply Placement.present _ _ _ _ _ hw
  change entries node ω j.1 j.2 = _
  rw [entries,hr,Option.bind_some]
  exact path_assigned r.cuts r.occ z

include hr hw in
theorem grid_point (k : Fin (Full.cap m)) (j : Role m) (a : Bool)
    (i : ℕ) (hi : i ∈ r.X.occupied (u+j.1.val)) (he : indicates j.2.1 a i (r.x/2^j.1.val)) :
    let h := u+j.1.val
    ((placement node d hn).data w (paddedColors (j.2.1,a)) (grid j k)).point ω =
      (gridBlock r.cuts r.occ k j.1 i hi (near he) a).origin
        (d.T h) (d.separated h) (d.start h).ge w.2 := by
  intro h
  apply Placement.present _ _ _ _ _ hw
  change entries node ω _ _ = _
  rw [entries,hr,Option.bind_some]
  exact grid_assigned r.cuts r.occ k j a i hi he

end
end IntervalSums.RankData.Cuts
