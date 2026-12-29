/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.NodeRoutes
public import IntervalSums.BlockCoordinates

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Physical descriptions for all verification paths at a node

The tuple fixes three local physical cuts. Neither the absolute rank nor
the distant source index is used to choose a reference. Only in the proof
of the truthful placement do we use the particular shifted rank vector.
-/
namespace IntervalSums.RankData
open Classical Upper Upper.NamedKey Upper.NamedKey.PatternRoles
  Upper.NamedKey.ExpandedPositions Upper.NamedKey.DownSlots
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H m u x e : ℕ} {X : RankData n H}

namespace Arm
variable (a : X.Arm m u x)

def crossing : Crossing X a.k :=
  ⟨a.h,a.i,a.sourceRight,a.left_mem,a.right_mem,a.meet,a.separate⟩

theorem at_meeting (he : a.t = a.k.val) :
    (X.block (u-1) (2*x+1)).lo = (X.block a.h a.i).hi + 1 := by
  have hp := a.distance_pos
  have hs : a.t-1 < a.k.val := by omega
  have ht := a.height
  have hx := a.meeting_node he
  have hl := X.extreme a.left_mem a.right_mem (a.separate _ hs)
  rw [show a.h+(a.t-1) = u-1 by omega] at hl
  have hy : (a.i+1)/2^(a.t-1) = 2*x+1 := by
    apply (meeting_children (a.separate _ hs) _ _).2
    · rw [show a.t-1+1 = a.t by omega]; exact hx.1
    · rw [show a.t-1+1 = a.t by omega]; exact hx.2
  rw [hy] at hl
  exact hl.2.trans (X.touch a.left_mem a.right_mem).symm

end Arm

structure Cuts where
  lo : ℕ
  hi : ℕ
  split : ℕ

namespace Cuts
variable (C : Cuts) (c : Fin 4 ↪ Fin e)

/-- Only a tuple with a crossing at the meeting needs the split cut. -/
structure Correct (X : RankData n H) (m u x : ℕ) : Prop where
  left : C.lo = (X.block u x).lo
  right : C.hi = (X.block u x).hi+1
  middle : ∀ a : X.Arm m u x, a.t = a.k.val → C.split = (X.block (u-1) (2*x+1)).lo

def atNode (X : RankData n H) (u x : ℕ) : Cuts :=
  ⟨(X.block u x).lo,(X.block u x).hi+1,(X.block (u-1) (2*x+1)).lo⟩

theorem correct_at (X : RankData n H) (m u x : ℕ) :
    (atNode X u x).Correct X m u x := ⟨rfl,rfl,fun _ _ => rfl⟩

def onRight (b : Fin e) := ∃ y, c (Arm.colors (true,y)) = b

local instance (b : Fin e) : Decidable (onRight c b) :=
  inferInstanceAs (Decidable (∃ y, c (Arm.colors (true,y)) = b))

theorem right_iff (r s : Bool) : onRight c (c (Arm.colors (r,s))) ↔ r = true := by
  constructor
  · rintro ⟨y,hy⟩
    exact (congrArg Prod.fst (Arm.colors.injective (c.injective hy))).symm
  · rintro rfl
    exact ⟨s,rfl⟩

def ref (b : Fin e) (j : Source m) :=
  match j.2 with
  | .inl t => if t.val = j.1.val then C.split else if onRight c b then C.lo else C.hi
  | .inr _ => C.lo

variable {C} (ok : C.Correct X m u x)
include ok in
theorem arm_ref (a : X.Arm m u x) :
    C.ref c (c a.slot.1) (Route.source a.route) = (X.block a.h a.i).hi+1 := by
  change (if a.t = a.k.val then C.split else
    if onRight c (c (Arm.colors (a.right,a.sourceRight))) then C.lo else C.hi) = _
  simp only [right_iff,ok.left,ok.right]
  split
  · rename_i h
    exact (ok.middle _ h).trans (a.at_meeting h)
  · rename_i h
    have he := a.boundary (lt_of_le_of_ne a.within h)
    cases hr : a.right <;> simpa [hr] using he

def pathIndex (X : RankData n H) (m u x : ℕ) :
    X.Paths m u x ↪ Fin e × Source m where
  toFun z := ((Paths.slot c z).1,Route.source (Paths.slot c z).2)
  inj' _ _ he := (X.pathsAt m u x c).injective
    (Prod.ext (Prod.mk.inj he).1 (Route.injective (Prod.mk.inj he).2))

def pathBlock (ok : C.Correct X m u x) (z : X.Paths m u x) :
    let j := pathIndex c X m u x z
    Touching n j.2.1 (C.ref c j.1 j.2) := by
  cases z with
  | inl a =>
    exact a.crossing.atCut (t := C.ref c (c a.slot.1) (Route.source a.route))
      (Or.inl (by rw [arm_ref c ok a]; exact
        ⟨(X.block a.h a.i).nonempty.trans (Nat.le_succ _),le_rfl⟩))
      ⟨2 * Full.cap m - a.t,by omega⟩ a.slot.1
  | inr v =>
    exact (ok.left.symm ▸ v.touching : Touching n v.k C.lo)

def blocks (ok : C.Correct X m u x)
    (rest : ∀ b (i : Source m), Option (Touching n i.1 (C.ref c b i)))
    (b : Fin e) (i : Source m) :=
  put (D := fun w : Fin e × Source m => Option (Touching n w.2.1 (C.ref c w.1 w.2)))
    (pathIndex c X m u x) (fun z => some (pathBlock c ok z)) (fun w => rest w.1 w.2) (b,i)

variable (rest : ∀ b (i : Source m), Option (Touching n i.1 (C.ref c b i)))

theorem assigned (z : X.Paths m u x) :
    let j := pathIndex c X m u x z
    blocks c ok rest j.1 j.2 = some (pathBlock c ok z) :=
  put_at (D := fun w : Fin e × Source m => Option (Touching n w.2.1 (C.ref c w.1 w.2)))
    (pathIndex c X m u x) (fun z => some (pathBlock c ok z)) (fun w => rest w.1 w.2) z

theorem grid_kept (b : Fin e) (j : Role m) (k : Fin (Full.cap m)) :
    blocks c ok rest b (grid j k) = rest b (grid j k) :=
  put_other (D := fun w : Fin e × Source m => Option (Touching n w.2.1 (C.ref c w.1 w.2)))
    (pathIndex c X m u x) (fun z => some (pathBlock c ok z)) (fun w => rest w.1 w.2)
    (b,grid j k) (fun z he => Route.disjoint (Paths.slot c z).2 j k (congrArg Prod.snd he))

end Cuts
end
end IntervalSums.RankData
