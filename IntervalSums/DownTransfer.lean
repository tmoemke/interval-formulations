/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.GridPhysical
public import IntervalSums.PatternRolesWatchPoint

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Transferring a verification below its source

At positive depth the parent slot uses the same layer and distance
and has one less step to the source. Its requested pivots cover the
child's requests. The two local headers may differ, but a common seed
and the same two blocks give the same physical point and policy.
-/
namespace IntervalSums
open Classical Upper Upper.NamedKey Upper.NamedKey.GridFit Comparison.Pivot.Band
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions Upper.NamedKey.DownSlots RankData
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H m u x u' x' P L : ℕ} {C C' : Cuts} {Ω I B : Type} {X X' : RankData n H}

namespace Upper.NamedKey.DownSlots.Visit
variable (v : X.Down m u x)

/-- A visit on a parent whose level and index agree propositionally
with the ones computed at the child. -/
def up (hX : X' = X) (hu : u' = u+1) (hx : x' = x/2)
    (hv : 0 < v.depth) : X'.Down m u' x' where
  k := v.k
  depth := v.depth-1
  source := v.source
  target := v.target
  node := by rw [hX,hu,hx]; exact (v.parent hv).node
  fit := (v.parent hv).fit
  ancestor := by rw [hx]; exact (v.parent hv).ancestor
  occupied := by rw [hX,hu]; exact (v.parent hv).occupied
  near := v.near

/-- Identical source and target at the same absolute level. -/
structure Same (v' : X'.Down m u' x') : Prop where
  ranks : X = X'
  height : u+v.depth = u'+v'.depth
  source : v.source = v'.source
  target : v.target = v'.target
  distance : v.k = v'.k

theorem same_up (hX : X' = X) (hu : u' = u+1) (hx : x' = x/2)
    (hv : 0 < v.depth) : v.Same (v.up hX hu hx hv) := by
  refine ⟨hX.symm,?_,rfl,rfl,rfl⟩
  change u+v.depth = u'+(v.depth-1)
  omega

theorem up_scope_subset (hX : X' = X) (hu : u' = u+1) (hx : x' = x/2)
    (hv : 0 < v.depth) (turn : B → Fin (2^L)) (b b' : B) {bit : Bool}
    (ht : turn b = Turns.descend (turn b') bit) :
    (v.scope turn b).K ⊆ ((v.up hX hu hx hv).scope turn b').K := by
  subst X' u' x'
  exact v.scope_subset turn b hv ht

theorem up_memory_subset (hX : X' = X) (hu : u' = u+1) (hx : x' = x/2)
    (hv : 0 < v.depth) (L : ℕ) :
    (v.scope id (Turns.memory L x)).K ⊆
      ((v.up hX hu hx hv).scope id (Turns.memory L x')).K := by
  subst X' u' x'
  exact v.memory_subset hv L

variable {v} {v' : X'.Down m u' x'} (h : v.Same v')
include h

theorem Same.symm : v'.Same v :=
  ⟨h.ranks.symm,h.height.symm,h.source.symm,h.target.symm,h.distance.symm⟩

theorem Same.color : v.color = v'.color := by
  rw [Visit.color,Visit.color,h.source,h.target]

theorem Same.blocks (ok : C.Correct X m u x) (ok' : C'.Correct X' m u' x') :
    (Cuts.pathBlock Cuts.colors ok (.inr v)).source =
      (Cuts.pathBlock Cuts.colors ok' (.inr v')).source ∧
    (Cuts.pathBlock Cuts.colors ok (.inr v)).target =
      (Cuts.pathBlock Cuts.colors ok' (.inr v')).target := by
  obtain ⟨a,b⟩ := Cuts.down_blocks ok v
  obtain ⟨a',b'⟩ := Cuts.down_blocks ok' v'
  rw [a,b,a',b',src,dst,src,dst,h.height,h.source,h.target,h.ranks]
  exact ⟨rfl,rfl⟩

end Upper.NamedKey.DownSlots.Visit

namespace RankData.Cuts

/-- Recover the supplying parent position from the child's slot alone. -/
def downParentSlot (z : Fin 16 × Route m) : Fin 16 × Route m :=
  (z.1,⟨z.2.1,match z.2.2 with
    | .inl t => .inl t
    | .inr t => .inr ⟨t.val-1,by omega⟩⟩)

def downChildSlot (z : Fin 16 × Route m) : Fin 16 × Route m :=
  (z.1,⟨z.2.1,match z.2.2 with
    | .inl t => .inl t
    | .inr t => .inr ⟨min (t.val+1) m,by omega⟩⟩)

variable (v : X.Down m u x)

theorem down_parent_slot (hX : X' = X) (hu : u' = u+1) (hx : x' = x/2)
    (hv : 0 < v.depth) :
    downParentSlot (Paths.slot colors (.inr v)) =
      Paths.slot colors (.inr (v.up hX hu hx hv)) := rfl

theorem down_child_slot (hX : X' = X) (hu : u' = u+1) (hx : x' = x/2)
    (hv : 0 < v.depth) :
    downChildSlot (Paths.slot colors (.inr (v.up hX hu hx hv))) =
      Paths.slot colors (.inr v) := by
  change (firstThree colors v.color,(⟨v.k,.inr ⟨min (v.depth-1+1) m,by omega⟩⟩ : Route m)) =
    (firstThree colors v.color,(⟨v.k,.inr ⟨v.depth,v.level.isLt⟩⟩ : Route m))
  simp only [Nat.sub_add_cancel hv,min_eq_left v.depth_le]

theorem down_parent (r : Realized n H m u C) (r' : Realized n H m u' C')
    (hX : r'.X = r.X) (hu : u' = u+1) (hx : r'.x = r.x/2)
    (v : r.X.Down m u r.x) (hv : 0 < v.depth) :
    ∃ v' : r'.X.Down m u' r'.x, v.Same v' ∧ v'.color = v.color ∧ v'.depth = v.depth-1 ∧
      downParentSlot (Paths.slot colors (.inr v)) = Paths.slot colors (.inr v') :=
  ⟨v.up hX hu hx hv,v.same_up hX hu hx hv,rfl,rfl,rfl⟩

section Physical

variable (node : Ω → Option (Realized n H m u C))
    (node' : Ω → Option (Realized n H m u' C'))
    [Fintype I] (d : Heights n I H) (hn : 0 < n) {ω : Ω}
    (r : Realized n H m u C) (r' : Realized n H m u' C')
    (hr : node ω = some r) (hr' : node' ω = some r')
    (w w' : Context n m P (ExpandedPositions.width 16 m))
    (hw : w.1 = (placement node d hn).choose P ω)
    (hw' : w'.1 = (placement node' d hn).choose P ω)
    {v : r.X.Down m u r.x} {v' : r'.X.Down m u' r'.x} (h : v.Same v')

include hr hr' hw hw'

include h in
theorem down_points (seed : w.2 = w'.2) :
    let j := Paths.slot colors (.inr v)
    let j' := Paths.slot colors (.inr v')
    HEq (((placement node d hn).data w j.1 (Route.source j.2)).point ω)
      (((placement node' d hn).data w' j'.1 (Route.source j'.2)).point ω) := by
  intro j j'
  have ha := path_point node d hn r hr w hw (.inr v)
  have hb := path_point node' d hn r' hr' w' hw' (.inr v')
  refine (heq_of_eq ha).trans (HEq.trans ?_ (heq_of_eq hb.symm))
  rw [seed]
  obtain ⟨hs,ht⟩ := h.blocks r.cuts r'.cuts
  exact same_origin d _ _ _ h.distance h.height hs ht

include h in
theorem down_policies (α : I → ℝ) :
    pathPolicy (placement node d hn) w d u α (Paths.slot colors (.inr v)) =
      pathPolicy (placement node' d hn) w' d u' α (Paths.slot colors (.inr v')) := by
  rw [pathPolicy_down node d hn r hr w hw α v,pathPolicy_down node' d hn r' hr' w' hw' α v']
  simp only [h.height,h.source,h.target,h.distance,h.ranks]

theorem down_read (seed : w.2 = w'.2) (α : I → ℝ)
    (s : Origin.Scope v.k) (s' : Origin.Scope v'.k)
    (ht : Point.smaller h.distance.symm s' s) :
    let j := Paths.slot colors (.inr v)
    let j' := Paths.slot colors (.inr v')
    let A := (placement node d hn).data w j.1 (Route.source j.2)
    let A' := (placement node' d hn).data w' j'.1 (Route.source j'.2)
    Point.read A' A h.distance.symm s' s ht
      (A'.scan (pathPolicy (placement node' d hn) w' d u' α j') s' ω) =
      some (A.scan (pathPolicy (placement node d hn) w d u α j) s ω) := by
  intro j j' A A'
  exact Point.read_scan A' A _ s' s ht
    (down_points node node' d hn r r' hr hr' w w' hw hw' h seed).symm
    (down_policies node node' d hn r r' hr hr' w w' hw hw' h α).symm

/-- At the remembered turns the restriction of the parent's scan
recovers precisely the child's scan, despite the different headers. -/
theorem down_memory_read (seed : w.2 = w'.2) (α : I → ℝ)
    (hX : r'.X = r.X) (hu : u' = u+1) (hx : r'.x = r.x/2)
    (v : r.X.Down m u r.x) (hv : 0 < v.depth) (L : ℕ) :
    let v' := v.up hX hu hx hv
    let j := Paths.slot colors (.inr v)
    let j' := Paths.slot colors (.inr v')
    let A := (placement node d hn).data w j.1 (Route.source j.2)
    let A' := (placement node' d hn).data w' j'.1 (Route.source j'.2)
    let s := v.scope id (Turns.memory L r.x)
    let s' := v'.scope id (Turns.memory L r'.x)
    Point.read A' A rfl s' s (v.up_memory_subset hX hu hx hv L)
      (A'.scan (pathPolicy (placement node' d hn) w' d u' α j') s' ω) =
      some (A.scan (pathPolicy (placement node d hn) w d u α j) s ω) :=
  down_read node node' d hn r r' hr hr' w w' hw hw' (v.same_up hX hu hx hv) seed α
    _ _ (v.up_memory_subset hX hu hx hv L)

end Physical
end RankData.Cuts
end
end IntervalSums
