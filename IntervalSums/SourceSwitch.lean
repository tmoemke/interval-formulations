/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.PathReading
public import IntervalSums.ReadSlot

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Switching from a neighboring comparison to the descending copy

At the occupied source, the outgoing arm and the initial descending
visit represent the same ordered pair of blocks. The two addresses
are fixed by the meeting distance and the side of the source.
-/
namespace IntervalSums.RankData.Cuts
open Classical Upper Upper.NamedKey Upper.NamedKey.GridFit Comparison.Pivot.Band
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions Upper.NamedKey.DownSlots
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H m u x P L : ℕ} {C : Cuts} {Ω I B : Type} {X : RankData n H}

def switchUpSlot (k : Fin (Full.cap m)) (b : Bool) : Fin 16 × Route m :=
  (colors (Arm.colors (b,b)),⟨k,.inl ⟨0,by omega⟩⟩)

def switchDownSlot (k : Fin (Full.cap m)) (b : Bool) : Fin 16 × Route m :=
  (firstThree colors (if b then 1 else 2),⟨k,.inr 0⟩)

theorem switchUpSlot_fits (k : Fin (Full.cap m)) (b : Bool) :
    Placement.fits (switchUpSlot k b).2.1 (Route.level (switchUpSlot k b).2) := True.intro

theorem switchDownSlot_fits (k : Fin (Full.cap m)) (b : Bool) :
    Placement.fits (switchDownSlot k b).2.1 (Route.level (switchDownSlot k b).2) :=
  Nat.zero_le _

theorem switchUpSlot_full (k : Fin (Full.cap m)) (b : Bool) (turn : B → Fin (2^L))
    (u : ℕ) (y : B) :
    (Placement.scopeAt turn u y _ _ (switchUpSlot_fits k b)).K = Finset.univ := rfl

theorem switchDownSlot_full (k : Fin (Full.cap m)) (b : Bool) (turn : B → Fin (2^L))
    (u : ℕ) (y : B) :
    (Placement.scopeAt turn u y _ _ (switchDownSlot_fits k b)).K = Finset.univ :=
  MarkRoute.verification_start turn u (m-k.val/2) y

section
variable (a : X.Arm m u x) (h : a.t = 0) (hs : a.right = a.sourceRight)

include h in
private theorem switch_height : a.h = u := by simpa [h] using a.height

def switchDown : X.Down m u x where
  k := a.k
  depth := 0
  source := a.blockIndex
  target := if a.sourceRight then a.i else a.i+1
  node := a.node_mem
  fit := Nat.zero_le _
  ancestor := by simpa [h,hs,Arm.blockIndex] using a.node
  occupied := by
    split
    · simpa [switch_height a h] using a.left_mem
    · simpa [switch_height a h] using a.right_mem
  near := by cases b : a.sourceRight <;> simp [Arm.blockIndex,b]

include h hs in
theorem switchUpSlot_eq :
    Paths.slot colors (.inl a) = switchUpSlot a.k a.sourceRight := by
  change (colors (Arm.colors (a.right,a.sourceRight)),a.route) = _
  rw [hs]
  exact Prod.ext rfl (congrArg (fun t : Fin (1+a.k.val) =>
    (⟨a.k,.inl t⟩ : Route m)) (Fin.ext h))

theorem switchDownSlot_eq :
    Paths.slot colors (.inr (switchDown a h hs)) = switchDownSlot a.k a.sourceRight := by
  let v := switchDown a h hs
  change (firstThree colors v.color,v.route) = _
  have hc : v.color = if a.sourceRight then 1 else 2 := by
    cases b : a.sourceRight <;> simp [v,Visit.color,switchDown,Arm.blockIndex,b]
  rw [hc]
  rfl

theorem switch_blocks (ok : C.Correct X m u x) :
    (pathBlock colors ok (.inl a)).source = (pathBlock colors ok (.inr (switchDown a h hs))).source ∧
    (pathBlock colors ok (.inl a)).target = (pathBlock colors ok (.inr (switchDown a h hs))).target := by
  rw [(down_blocks ok (switchDown a h hs)).1,(down_blocks ok (switchDown a h hs)).2]
  change (if a.sourceRight then X.block a.h (a.i+1) else X.block a.h a.i) =
      X.block u a.blockIndex ∧
    (if a.sourceRight then X.block a.h a.i else X.block a.h (a.i+1)) =
      X.block u (if a.sourceRight then a.i else a.i+1)
  rw [switch_height a h]
  cases b : a.sourceRight <;> simp [Arm.blockIndex,b]

end

variable (node : Ω → Option (Realized n H m u C)) [Fintype I] (d : Heights n I H) (hn : 0 < n)
    {ω : Ω} (r : Realized n H m u C) (hr : node ω = some r)
    (w : Context n m P (ExpandedPositions.width 16 m))
    (hw : w.1 = (placement node d hn).choose P ω)

private theorem same_point {k : Fin (Full.cap m)} {t t' z z' : ℕ}
    (a : Touching n k t) (b : Touching n k t') (seed : PhysicalSeeds m P)
    (he : z = z') (hs : a.source = b.source) (ht : a.target = b.target) :
    a.origin (d.T z) (d.separated z) (d.start z).ge seed =
      b.origin (d.T z') (d.separated z') (d.start z').ge seed := by
  subst z'
  exact Touching.origin_eq _ _ _ _ a b hs (by simp only [Touching.span,hs,ht])

include hr hw in
theorem switch_point (a : r.X.Arm m u r.x) (h : a.t = 0) (hs : a.right = a.sourceRight) :
    let loc := switchUpSlot a.k a.sourceRight
    let dest := switchDownSlot a.k a.sourceRight
    ((placement node d hn).data w loc.1 (Route.source loc.2)).point ω =
      ((placement node d hn).data w dest.1 (Route.source dest.2)).point ω := by
  intro loc dest
  let v := switchDown a h hs
  have tr (p q : Fin 16 × Route m) (e : p = q) :
      HEq (((placement node d hn).data w p.1 (Route.source p.2)).point ω)
        (((placement node d hn).data w q.1 (Route.source q.2)).point ω) := by
    subst q
    rfl
  have tr₂ := tr _ _ (switchDownSlot_eq a h hs)
  refine eq_of_heq ((tr _ _ (switchUpSlot_eq a h hs).symm).trans
    (HEq.trans (heq_of_eq ?_) tr₂))
  refine (path_point node d hn r hr w hw (.inl a)).trans
    (Eq.trans ?_ (path_point node d hn r hr w hw (.inr v)).symm)
  obtain ⟨hl,hr'⟩ := switch_blocks a h hs r.cuts
  refine same_point d _ _ _ ?_ hl hr'
  change levelAt u (Route.source a.route) = levelAt u (Route.source v.route)
  rw [arm_level,down_level,switch_height a h]
  rfl

include hr hw in
theorem switch_policy (α : I → ℝ) (a : r.X.Arm m u r.x) (h : a.t = 0)
    (hs : a.right = a.sourceRight) :
    pathPolicy (placement node d hn) w d u α (switchUpSlot a.k a.sourceRight) =
      pathPolicy (placement node d hn) w d u α (switchDownSlot a.k a.sourceRight) := by
  rw [← switchUpSlot_eq a h hs,← switchDownSlot_eq a h hs,
    pathPolicy_arm node d hn r hr w hw α a,
    pathPolicy_down node d hn r hr w hw α (switchDown a h hs)]
  cases b : a.sourceRight <;> simp [switch_height a h,switchDown,Arm.blockIndex,b]

include hr hw in
theorem switch_enabled (a : r.X.Arm m u r.x) (h : a.t = 0) (hs : a.right = a.sourceRight) :
    Placement.enabled w.1 (switchUpSlot a.k a.sourceRight) ∧
      Placement.enabled w.1 (switchDownSlot a.k a.sourceRight) := by
  rw [← switchUpSlot_eq a h hs,← switchDownSlot_eq a h hs]
  exact ⟨enabled node d hn r hr w hw _,enabled node d hn r hr w hw _⟩

theorem switch_smaller (k : Fin (Full.cap m)) (b : Bool) (turn : B → Fin (2^L))
    (u : ℕ) (y : B) :
    Point.smaller rfl (Placement.scopeAt turn u y _ _ (switchUpSlot_fits k b))
      (Placement.scopeAt turn u y _ _ (switchDownSlot_fits k b)) :=
  Finset.subset_univ _

include hr hw in
/-- The up-arm observation determines the descending observation at
the source, even though their references and trace types may differ. -/
theorem switch_scan (α : I → ℝ) (a : r.X.Arm m u r.x) (h : a.t = 0)
    (hs : a.right = a.sourceRight) (turn : B → Fin (2^L)) (y : B) :
    let loc := switchUpSlot a.k a.sourceRight
    let dest := switchDownSlot a.k a.sourceRight
    let A := (placement node d hn).data w loc.1 (Route.source loc.2)
    let D := (placement node d hn).data w dest.1 (Route.source dest.2)
    let s := Placement.scopeAt turn u y _ _ (switchUpSlot_fits a.k a.sourceRight)
    let t := Placement.scopeAt turn u y _ _ (switchDownSlot_fits a.k a.sourceRight)
    let p := pathPolicy (placement node d hn) w d u α
    Point.read A D rfl s t (switch_smaller a.k a.sourceRight turn u y) (A.scan (p loc) s ω) =
      some (D.scan (p dest) t ω) := by
  intro loc dest A D s t p
  exact Point.read_scan A D rfl s t _
    (heq_of_eq (switch_point node d hn r hr w hw a h hs))
    (switch_policy node d hn r hr w hw α a h hs)

include hr hw in
theorem switch_forecast (α : I → ℝ) (a : r.X.Arm m u r.x) (h : a.t = 0)
    (hs : a.right = a.sourceRight) (turn : B → Fin (2^L)) (y : B) :
    let loc := switchUpSlot a.k a.sourceRight
    let dest := switchDownSlot a.k a.sourceRight
    let A := (placement node d hn).data w loc.1 (Route.source loc.2)
    let D := (placement node d hn).data w dest.1 (Route.source dest.2)
    let s := Placement.scopeAt turn u y _ _ (switchUpSlot_fits a.k a.sourceRight)
    let t := Placement.scopeAt turn u y _ _ (switchDownSlot_fits a.k a.sourceRight)
    let p := pathPolicy (placement node d hn) w d u α
    Point.forecast A s a.k rfl (p loc) (A.scan (p loc) s ω) =
      Point.forecast D t a.k rfl (p dest) (D.scan (p dest) t ω) := by
  intro loc dest A D s t p
  refine Eq.trans (b := D.vector (p dest) ω) ?_ ?_
  · exact Point.forecast_scan A D rfl s (switchUpSlot_full a.k a.sourceRight turn u y)
      (heq_of_eq (switch_point node d hn r hr w hw a h hs))
      (switch_policy node d hn r hr w hw α a h hs)
  · exact (Point.forecast_scan D D rfl t (switchDownSlot_full a.k a.sourceRight turn u y)
      (ω := ω) (ω' := ω) HEq.rfl (p := p dest) rfl).symm

end
end IntervalSums.RankData.Cuts
