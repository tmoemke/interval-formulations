/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PacketVerifierSource

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Comparing verification against a specified pair of rank blocks

A target is needed only for its two endpoint cuts and the orientation
used by the search policy. The complete rank block at the source gives
the coordinates of the verified pivots.
-/
namespace IntervalSums
open Classical Upper Upper.NamedKey Upper.NamedKey.GridFit Comparison.Pivot.Band
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions Upper.NamedKey.DownSlots RankData
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

attribute [local instance] Policy.fin

namespace Upper.NamedKey.GridFit.Origin
open Anchor.Subdivision
variable {m M : ℕ} {Ω : Type} {k : Fin (Full.cap m)} (A : Origin M Ω k)
    (B : Origin M Unit k) (p : Policy) {w : ℕ → ℝ} (hw : Monotone w)
    (y : Fin (perfect (m-k.val/2)).size → ℝ)

theorem from_header (hh : A.H = B.H) (hz : w = B.z ())
    (hy : ∀ F : A.On w, y = F.decoded hw p.α p.u B.seed (F.reply hw p.α p.u B.seed)) :
    y = B.vector p () := by
  subst w
  unfold On at hy
  rw [hh,← (B.W ()).scale] at hy
  exact hy (B.W ())

end Upper.NamedKey.GridFit.Origin

namespace Upper.NamedKey.ExpandedPositions.Heights
variable {n H m M : ℕ} {I : Type} [Fintype I] (d : Heights n I H)
  (h : ℕ) (B C : Marks.Block) (k : Fin (Full.cap m))

def pairOrigin (seed : PhysicalSeeds m M) : Origin M Unit k :=
  canonical k seed (d.T h) (d.separated h) (d.start h).ge B
    (max (d.T h (B.hi+1) - d.T h B.lo) (d.T h (C.hi+1) - d.T h C.lo)) (le_max_left ..)

def pairPolicy (P : ℕ) (α : I → ℝ) (dir : Option Bool) :=
  d.policy h α dir (some (Cuts.blockCells d.weighted h B C (d.T h) k P))

def pairVector (seed : PhysicalSeeds m M) (α : I → ℝ) (dir : Option Bool) :=
  (d.pairOrigin h B C k seed).vector (d.pairPolicy h B C k M α dir) ()

end Upper.NamedKey.ExpandedPositions.Heights

namespace RankData.Cuts
variable {n H m u P : ℕ} {C : Cuts} {Ω I : Type}
    (node : Ω → Option (Realized n H m u C))
    [Fintype I] (d : Heights n I H) (hn : 0 < n) {ω : Ω}
    (r : Realized n H m u C) (hr : node ω = some r)
    (w : Context n m P (ExpandedPositions.width 16 m))
    (hw : w.1 = (placement node d hn).choose P ω)

/-- The three descending colors at a source are self, target on the
left, and target on the right, in that order. -/
def sourceColor (dir : Option Bool) : Fin 16 :=
  firstThree colors (match dir with | none => 0 | some true => 1 | some false => 2)

def sourceSlot (k : Fin (Full.cap m)) (dir : Option Bool) : Fin 16 × Route m :=
  (sourceColor dir,⟨k,.inr 0⟩)

def direction (x y : ℕ) : Option Bool :=
  if y = x then none else some (decide (y < x))

include hr hw in
theorem pair_at (α : I → ℝ) (k : Fin (Full.cap m)) (y : ℕ) (hy : y ∈ r.X.occupied u)
    (hne : y = r.x ∨ y+1 = r.x ∨ r.x+1 = y)
    (B E : Marks.Block) (hlo : B.lo = C.lo) (hhi : B.hi + 1 = C.hi)
    (hl : E.lo = (r.X.block u y).lo) (hh : E.hi = (r.X.block u y).hi) :
    let j := sourceSlot k (direction r.x y)
    let p := placement node d hn
    Placement.enabled w.1 j ∧
    pathHeader p w j = (d.pairOrigin u B E k w.2).H ∧
    pathPolicy p w d u α j = d.pairPolicy u B E k P α (direction r.x y) := by
  intro j p
  let v : r.X.Down m u r.x := ⟨k,0,r.x,y,r.occ,Nat.zero_le _,by simp,hy,hne⟩
  have he : j = Paths.slot colors (.inr v) := by
    change (sourceColor (direction r.x y),(⟨k,.inr 0⟩ : Route m)) =
      (firstThree colors v.color,v.route)
    unfold sourceColor direction Visit.color
    dsimp only [v]
    by_cases h : y = r.x
    · rw [if_pos h,if_pos h]; rfl
    rw [if_neg h,if_neg h]
    by_cases ht : y < r.x
    · rw [if_pos ht,decide_eq_true ht]; rfl
    rw [if_neg ht,decide_eq_false ht]; rfl
  rw [he]
  refine ⟨enabled node d hn r hr w hw _,?_,?_⟩
  · have hp := congrArg OriginData.H (path_point node d hn r hr w hw (.inr v))
    obtain ⟨hs,ht⟩ := down_blocks r.cuts v
    refine hp.trans ?_
    have hb : B.hi = (r.X.block u r.x).hi := Nat.succ.inj (hhi.trans r.cuts.right)
    change (ShortHeader.absolute P (k,0,0)
      (d.T u (pathBlock colors r.cuts (.inr v)).source.lo)
      (d.T u ((pathBlock colors r.cuts (.inr v)).source.hi+1))
      ((pathBlock colors r.cuts (.inr v)).span (d.T u))).physical P = _
    rw [Touching.span,hs,ht]
    change _ = (ShortHeader.absolute P (k,0,0) (d.T u B.lo) (d.T u (B.hi+1))
      (max (d.T u (B.hi+1) - d.T u B.lo) (d.T u (E.hi+1) - d.T u E.lo))).physical P
    rw [hb,hlo,r.cuts.left,hl,hh]
    rfl
  · have hb : B.hi = (r.X.block u r.x).hi := Nat.succ.inj (hhi.trans r.cuts.right)
    refine (pathPolicy_down node d hn r hr w hw α v).trans ?_
    unfold Heights.pairPolicy blockCells
    rw [hb,hlo,r.cuts.left,hl,hh]
    rfl

end RankData.Cuts
end
end IntervalSums
