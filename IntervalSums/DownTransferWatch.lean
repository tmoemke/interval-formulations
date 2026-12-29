/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IntervalSums.DownTransfer
public import IntervalSums.GridWatch

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option backward.privateInPublic true

/-!
# Restricting the installed parent monitor to descending requests

The read operation is fixed by the two monitors and the slot number.
Every enabled descending request of positive depth in the child can
be recovered from the parent, using the remembered turns at that edge.
-/
namespace IntervalSums
open Classical Upper Upper.NamedKey Upper.NamedKey.GridFit Comparison.Pivot.Band
  Upper.NamedKey.PatternRoles Upper.NamedKey.ExpandedPositions Upper.NamedKey.DownSlots RankData
noncomputable section

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {n H m u u' P L e e' : ℕ} {C C' : Cuts} {Ω Ω' I B Y Y' : Type}

namespace Upper.NamedKey.PatternRoles.Watch
variable (D' : Watch m e' P Ω' Y') (D : Watch m e P Ω Y) (s : Fin e' × Route m) (y : Y)

/-- Look up a single supplying position. Missing slots and incompatible
requests give no answer. This function requires no witness of occupation. -/
def readAt (z' : D'.Transcript) : Option ((D.data y).Trace (D.scope y)) :=
  if hs : ∃ y', D'.slot y' = s then
    let y' := hs.choose
    if hk : (D'.slot y').2.1 = (D.slot y).2.1 then
      if ht : Point.smaller hk (D'.scope y') (D.scope y) then
        Point.read (D'.data y') (D.data y) hk (D'.scope y') (D.scope y) ht (z' y')
      else none
    else none
  else none

theorem readAt_actual {ω : Ω} {ω' : Ω'} (y' : Y') (hs : D'.slot y' = s)
    (hk : (D'.slot y').2.1 = (D.slot y).2.1)
    (ht : Point.smaller hk (D'.scope y') (D.scope y))
    (he : HEq ((D'.data y').point ω') ((D.data y).point ω)) (hp : D'.policy y' = D.policy y) :
    D'.readAt D s y (D'.actual ω') = some (D.actual ω y) := by
  have ha : ∃ i, D'.slot i = s := ⟨y',hs⟩
  have hb : ha.choose = y' := D'.slot.injective (ha.choose_spec.trans hs.symm)
  subst y'
  simp only [readAt,dif_pos ha,dif_pos hk,dif_pos ht]
  exact Point.read_scan _ _ _ _ _ ht he hp

end Upper.NamedKey.PatternRoles.Watch

namespace RankData.Cuts

private theorem grid_empty (r : Realized n H m u C) (b : Fin 16) (t : Route m) :
    grids r.cuts r.occ b (Route.source t) = none := by
  rcases t with ⟨k,i|i⟩ <;> rfl

variable (node : Ω → Option (Realized n H m u C))
    (node' : Ω → Option (Realized n H m u' C'))
    [Fintype I] (d : Heights n I H) (hn : 0 < n) {ω : Ω}
    (r : Realized n H m u C) (r' : Realized n H m u' C')
    (hr : node ω = some r) (hr' : node' ω = some r')
    (w w' : Context n m P (ExpandedPositions.width 16 m))
    (hw : w.1 = (placement node d hn).choose P ω)
    (hw' : w'.1 = (placement node' d hn).choose P ω)
    (seed : w.2 = w'.2) (α : I → ℝ)

include hr hw in
/-- The selected header enables exactly the slots of actual paths. -/
theorem enabled_path (s : Fin 16 × Route m) (hs : Placement.enabled w.1 s) :
    ∃ z : r.X.Paths m u r.x, Paths.slot colors z = s := by
  have he := ((Placement.enabled_iff w.1 (placement node d hn) ω hw s).mp hs).2
  change (entries node ω s.1 (Route.source s.2)).isSome at he
  rw [entries,hr,Option.bind_some,allBlocks,blocks] at he
  by_contra hn
  have h : ∀ z, pathIndex colors r.X m u r.x z ≠ (s.1,Route.source s.2) := by
    intro z hz
    exact hn ⟨z,Prod.ext (Prod.mk.inj hz).1 (Route.injective (Prod.mk.inj hz).2)⟩
  rw [put_other _ _ _ _ h] at he
  change (grids r.cuts r.occ s.1 (Route.source s.2)).isSome at he
  rw [grid_empty] at he
  contradiction

def downRead (v : r.X.Down m u r.x) : {s // Placement.enabled w.1 s} :=
  ⟨Paths.slot colors (.inr v),enabled node d hn r hr w hw (.inr v)⟩

include hr hr' hw hw' seed

theorem down_traces (hX : r'.X = r.X) (hu : u' = u+1) (hx : r'.x = r.x/2)
    (v : r.X.Down m u r.x) (hv : 0 < v.depth) (L : ℕ) :
    let D := monitor (placement node d hn) w d u α id (Turns.memory L r.x)
    let D' := monitor (placement node' d hn) w' d u' α id (Turns.memory L r'.x)
    let y := downRead node d hn r hr w hw v
    D'.readAt D (downParentSlot (D.slot y)) y (D'.actual ω) = some (D.actual ω y) := by
  intro D D' y
  let y' := downRead node' d hn r' hr' w' hw' (v.up hX hu hx hv)
  have h := v.same_up hX hu hx hv
  exact D'.readAt_actual D _ y y' rfl rfl (v.up_memory_subset hX hu hx hv L)
    (down_points node node' d hn r r' hr hr' w w' hw hw' h seed).symm
    (down_policies node node' d hn r r' hr hr' w w' hw hw' h α).symm

/-- The selector and its domain are both independent of the sample. -/
theorem down_all (hX : r'.X = r.X) (hu : u' = u+1) (hx : r'.x = r.x/2)
    (b b' : Fin (2^L)) (hb : b = Turns.memory L r.x) (hb' : b' = Turns.memory L r'.x)
    (y : {s // Placement.enabled w.1 s}) (hy : 0 < ((Route.level y.val.2).getD 0).val) :
    let D := monitor (placement node d hn) w d u α id b
    let D' := monitor (placement node' d hn) w' d u' α id b'
    D'.readAt D (downParentSlot (D.slot y)) y (D'.actual ω) = some (D.actual ω y) := by
  subst b b'
  obtain ⟨s,hs⟩ := y
  obtain ⟨z,hz⟩ := enabled_path node d hn r hr w hw s hs
  subst s
  cases z with
  | inl a => exact (Nat.lt_irrefl 0 hy).elim
  | inr v => exact down_traces node node' d hn r r' hr hr' w w' hw hw' seed α hX hu hx v hy L

end RankData.Cuts
end
end IntervalSums
